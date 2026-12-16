mod mappings;

mod ghostty;
mod hyperlinks;
mod pty_info;
pub mod terminal_settings;

use anyhow::{Result, bail};
use futures_lite::future::yield_now;
use log::trace;

use futures::channel::mpsc::{UnboundedReceiver, unbounded};

use itertools::Itertools as _;
use mappings::mouse::{
    alt_scroll, grid_point, grid_point_and_side, mouse_button_report, mouse_moved_report,
    scroll_report,
};

use async_channel::{Receiver, Sender};
use collections::{HashMap, HashSet, VecDeque};
use futures::StreamExt;
use pty_info::{ProcessIdGetter, PtyProcessInfo};
use serde::{Deserialize, Serialize};
use settings::Settings;
use task::{HideStrategy, Shell, ShellKind, SpawnInTerminal};
use terminal_settings::{AlternateScroll, CursorShape as SettingsCursorShape, TerminalSettings};
use theme::{ActiveTheme, Theme};
use util::{ResultExt as _, paths::PathStyle, truncate_and_trailoff};

#[cfg(unix)]
use std::os::unix::process::ExitStatusExt;
use std::{
    any::Any,
    borrow::Cow,
    cell::OnceCell,
    cmp::{self, min},
    fmt::{self, Display, Formatter},
    ops::{BitOr, BitOrAssign, Deref, Range as StdRange},
    path::{Path, PathBuf},
    process::ExitStatus,
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
    time::{Duration, Instant},
};
use thiserror::Error;
use vte::ansi::{Attr, Handler, Processor, StdSyncHandler};
pub use vte::ansi::{Color, NamedColor, Rgb};

use gpui::{
    App, AppContext as _, BackgroundExecutor, Bounds, ClipboardItem, Context, EventEmitter, Hsla,
    Keystroke, Modifiers, MouseButton, MouseDownEvent, MouseMoveEvent, MouseUpEvent, Pixels,
    Point as GpuiPoint, Rgba, ScrollEvent, Size, Task, TouchPhase, Window, actions, black, px,
};

use crate::ghostty::PtySender;
use crate::hyperlinks::{HyperlinkMatch, RegexSearches, URL_REGEX, normalize_hyperlink_match};
use crate::mappings::colors::to_vte_rgb;
use crate::mappings::keys::to_esc_str;

/// Process-wide flag set by headless hosts (e.g. the eval CLI) that have no
/// controlling TTY. In such sandboxes PTY allocation and acquiring a
/// controlling terminal fail with `ENOTTY`, so when this is set terminals run
/// their command as a plain subprocess with piped output instead of through a
/// PTY. The normal editor leaves it unset to preserve the interactive PTY
/// experience.
#[derive(Clone, Copy, Default)]
pub struct HeadlessTerminal(pub bool);

impl gpui::Global for HeadlessTerminal {}

impl HeadlessTerminal {
    pub fn is_enabled(cx: &App) -> bool {
        cx.try_global::<Self>().is_some_and(|headless| headless.0)
    }
}

#[derive(Clone, Copy, Debug)]
enum Scroll {
    Delta(i32),
    PageUp,
    PageDown,
    Top,
    Bottom,
}

#[derive(Clone, Copy, Debug)]
enum ViMotion {
    Up,
    Down,
    Left,
    Right,
    First,
    Last,
    FirstOccupied,
    High,
    Middle,
    Low,
    WordLeft,
    WordRight,
    WordRightEnd,
    Bracket,
    ParagraphUp,
    ParagraphDown,
}

/// Bare URL regex for `GhosttyTerminal::hyperlink_at`, compiled once per process.
///
/// `URL_REGEX` is a constant covered by `hyperlinks::tests::test_url_regex`, so unwrapping is
/// safe.
static GHOSTTY_URL_REGEX: std::sync::LazyLock<regex::Regex> =
    std::sync::LazyLock::new(|| regex::Regex::new(URL_REGEX).unwrap());

#[derive(Clone, Debug)]
pub struct Search {
    /// Search regex applied by `GhosttyTerminal::search_matches` to the extracted buffer text.
    ghostty_search: regex::Regex,
}

impl Search {
    pub fn new(search: &str) -> Option<Self> {
        Some(Self {
            ghostty_search: regex::Regex::new(search).ok()?,
        })
    }
}

#[derive(Clone, Debug)]
struct Selection {
    ty: SelectionType,
    start: SelectionAnchor,
    end: SelectionAnchor,
    head: Point,
}

#[derive(Clone, Copy, Debug)]
struct SelectionAnchor {
    point: Point,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SelectionSide {
    Left,
    Right,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SelectionType {
    Simple,
    Semantic,
    Lines,
}

impl Selection {
    fn new(selection_type: SelectionType, point: Point) -> Self {
        let anchor = SelectionAnchor { point };
        Self {
            ty: selection_type,
            start: anchor,
            end: anchor,
            head: point,
        }
    }

    fn simple_range(range: Range) -> Self {
        let mut selection = Self::new(SelectionType::Simple, range.start());
        selection.update(range.end());
        selection
    }

    fn update(&mut self, point: Point) {
        self.end = SelectionAnchor { point };
        self.head = point;
    }
}

pub fn is_default_background_color(color: Color) -> bool {
    matches!(color, Color::Named(NamedColor::Background))
}

pub fn is_app_chosen_exact_color(color: Color) -> bool {
    matches!(color, Color::Spec(_) | Color::Indexed(16..=255))
}

pub type AnsiSpans = Vec<(StdRange<usize>, Option<Color>)>;

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ParsedAnsiText {
    pub text: String,
    pub foreground_spans: AnsiSpans,
    pub background_spans: AnsiSpans,
}

pub fn parse_ansi_text(input: &[u8]) -> ParsedAnsiText {
    let mut handler = StyledAnsiTextHandler::default();
    let mut processor = Processor::<StdSyncHandler>::default();
    processor.advance(&mut handler, input);
    handler.finish()
}

pub fn strip_ansi_text(input: &[u8]) -> String {
    let mut handler = PlainAnsiTextHandler::default();
    let mut processor = Processor::<StdSyncHandler>::default();
    processor.advance(&mut handler, input);
    handler.text
}

#[derive(Default)]
struct StyledAnsiTextHandler {
    text: String,
    foreground_spans: AnsiSpans,
    background_spans: AnsiSpans,
    current_foreground_range_start: usize,
    current_background_range_start: usize,
    current_foreground_color: Option<Color>,
    current_background_color: Option<Color>,
}

impl StyledAnsiTextHandler {
    fn finish(mut self) -> ParsedAnsiText {
        if self.current_foreground_range_start < self.text.len() {
            self.foreground_spans.push((
                self.current_foreground_range_start..self.text.len(),
                self.current_foreground_color,
            ));
        }

        if self.current_background_range_start < self.text.len() {
            self.background_spans.push((
                self.current_background_range_start..self.text.len(),
                self.current_background_color,
            ));
        }

        ParsedAnsiText {
            text: self.text,
            foreground_spans: self.foreground_spans,
            background_spans: self.background_spans,
        }
    }

    fn break_foreground_span(&mut self, color: Option<Color>) {
        self.foreground_spans.push((
            self.current_foreground_range_start..self.text.len(),
            self.current_foreground_color,
        ));
        self.current_foreground_color = color;
        self.current_foreground_range_start = self.text.len();
    }

    fn break_background_span(&mut self, color: Option<Color>) {
        self.background_spans.push((
            self.current_background_range_start..self.text.len(),
            self.current_background_color,
        ));
        self.current_background_color = color;
        self.current_background_range_start = self.text.len();
    }
}

impl Handler for StyledAnsiTextHandler {
    fn input(&mut self, c: char) {
        self.text.push(c);
    }

    fn linefeed(&mut self) {
        self.text.push('\n');
    }

    fn put_tab(&mut self, count: u16) {
        self.text.extend(std::iter::repeat_n('\t', count as usize));
    }

    fn terminal_attribute(&mut self, attr: Attr) {
        match attr {
            Attr::Foreground(color) => {
                self.break_foreground_span(Some(color));
            }
            Attr::Background(color) => {
                self.break_background_span(Some(color));
            }
            Attr::Reset => {
                self.break_foreground_span(None);
                self.break_background_span(None);
            }
            _ => {}
        }
    }
}

#[derive(Default)]
struct PlainAnsiTextHandler {
    text: String,
    line_start: usize,
}

impl Handler for PlainAnsiTextHandler {
    fn input(&mut self, c: char) {
        self.text.push(c);
    }

    fn linefeed(&mut self) {
        self.text.push('\n');
        self.line_start = self.text.len();
    }

    fn carriage_return(&mut self) {
        self.text.truncate(self.line_start);
    }

    fn put_tab(&mut self, count: u16) {
        self.text.extend(std::iter::repeat_n('\t', count as usize));
    }
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub struct Hyperlink {
    data: HyperlinkData,
}

#[derive(Debug, Clone, Eq, PartialEq)]
enum HyperlinkData {
    Owned { id: Option<Arc<str>>, uri: Arc<str> },
}

impl Hyperlink {
    pub fn new(id: Option<Arc<str>>, uri: Arc<str>) -> Self {
        Self {
            data: HyperlinkData::Owned { id, uri },
        }
    }

    pub fn id(&self) -> Option<&str> {
        match &self.data {
            HyperlinkData::Owned { id, .. } => id.as_deref(),
        }
    }

    pub fn uri(&self) -> &str {
        match &self.data {
            HyperlinkData::Owned { uri, .. } => uri,
        }
    }
}

/// Owned snapshot of the content and style of a terminal cell.
#[derive(Debug, Clone, Eq, PartialEq)]
pub struct Cell {
    character: char,
    /// Combining or zero-width codepoints following `character`.
    zerowidth: Vec<char>,
    foreground: Color,
    background: Color,
    hyperlink: Option<Hyperlink>,
    is_bold: bool,
    is_italic: bool,
    is_dim: bool,
    is_inverse: bool,
    is_wide_char_spacer: bool,
    has_underline: bool,
    has_undercurl: bool,
    has_strikeout: bool,
}

impl Default for Cell {
    fn default() -> Self {
        Self {
            character: '\0',
            zerowidth: Vec::new(),
            foreground: Color::Named(NamedColor::Foreground),
            background: Color::Named(NamedColor::Background),
            hyperlink: None,
            is_bold: false,
            is_italic: false,
            is_dim: false,
            is_inverse: false,
            is_wide_char_spacer: false,
            has_underline: false,
            has_undercurl: false,
            has_strikeout: false,
        }
    }
}

impl Cell {
    #[inline]
    pub fn character(&self) -> char {
        self.character
    }

    #[cfg(test)]
    pub(crate) fn set_character(&mut self, character: char) {
        self.character = character;
    }

    #[inline]
    pub fn foreground(&self) -> Color {
        self.foreground
    }

    #[inline]
    pub fn background(&self) -> Color {
        self.background
    }

    #[inline]
    pub fn zerowidth(&self) -> Option<&[char]> {
        (!self.zerowidth.is_empty()).then_some(&self.zerowidth)
    }

    #[cfg(test)]
    pub(crate) fn push_zerowidth(&mut self, character: char) {
        self.zerowidth.push(character);
    }

    #[inline]
    pub fn hyperlink(&self) -> Option<Hyperlink> {
        self.hyperlink.clone()
    }

    #[inline]
    pub fn is_inverse(&self) -> bool {
        self.is_inverse
    }

    #[inline]
    pub fn is_wide_char_spacer(&self) -> bool {
        self.is_wide_char_spacer
    }

    #[inline]
    pub fn is_dim(&self) -> bool {
        self.is_dim
    }

    #[inline]
    pub fn has_underline(&self) -> bool {
        self.has_underline
    }

    #[inline]
    pub fn has_undercurl(&self) -> bool {
        self.has_undercurl
    }

    #[inline]
    pub fn has_strikeout(&self) -> bool {
        self.has_strikeout
    }

    #[inline]
    pub fn is_bold(&self) -> bool {
        self.is_bold
    }

    #[inline]
    pub fn is_italic(&self) -> bool {
        self.is_italic
    }

    #[inline]
    pub fn has_visible_style_modifier(&self) -> bool {
        self.has_underline || self.has_strikeout || self.is_inverse
    }
}

#[derive(Debug, Clone)]
pub struct IndexedCell {
    pub point: Point,
    pub cell: Cell,
}

impl Deref for IndexedCell {
    type Target = Cell;

    #[inline]
    fn deref(&self) -> &Cell {
        &self.cell
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Modes(u32);

impl Modes {
    pub const NONE: Self = Self(0);
    pub const APP_CURSOR: Self = Self(1 << 0);
    pub const APP_KEYPAD: Self = Self(1 << 1);
    pub const SHOW_CURSOR: Self = Self(1 << 2);
    pub const LINE_WRAP: Self = Self(1 << 3);
    pub const ORIGIN: Self = Self(1 << 4);
    pub const INSERT: Self = Self(1 << 5);
    pub const LINE_FEED_NEW_LINE: Self = Self(1 << 6);
    pub const FOCUS_IN_OUT: Self = Self(1 << 7);
    pub const ALTERNATE_SCROLL: Self = Self(1 << 8);
    pub const BRACKETED_PASTE: Self = Self(1 << 9);
    pub const SGR_MOUSE: Self = Self(1 << 10);
    pub const UTF8_MOUSE: Self = Self(1 << 11);
    pub const ALT_SCREEN: Self = Self(1 << 12);
    pub const MOUSE_REPORT_CLICK: Self = Self(1 << 13);
    pub const MOUSE_DRAG: Self = Self(1 << 14);
    pub const MOUSE_MOTION: Self = Self(1 << 15);
    pub const VI: Self = Self(1 << 16);
    pub const MOUSE_MODE: Self =
        Self(Self::MOUSE_REPORT_CLICK.0 | Self::MOUSE_DRAG.0 | Self::MOUSE_MOTION.0);

    pub const fn empty() -> Self {
        Self::NONE
    }

    pub const fn contains(self, other: Self) -> bool {
        self.0 & other.0 == other.0
    }

    pub const fn intersects(self, other: Self) -> bool {
        self.0 & other.0 != 0
    }

    pub fn insert(&mut self, other: Self) {
        self.0 |= other.0;
    }

    pub fn remove(&mut self, other: Self) {
        self.0 &= !other.0;
    }
}

impl BitOr for Modes {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self::Output {
        Self(self.0 | rhs.0)
    }
}

impl BitOrAssign for Modes {
    fn bitor_assign(&mut self, rhs: Self) {
        self.insert(rhs);
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Cursor {
    pub shape: CursorShape,
    pub point: Point,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CursorShape {
    Block,
    Underline,
    Bar,
    HollowBlock,
    Hidden,
}

impl From<SettingsCursorShape> for CursorShape {
    fn from(shape: SettingsCursorShape) -> Self {
        match shape {
            SettingsCursorShape::Block => Self::Block,
            SettingsCursorShape::Underline => Self::Underline,
            SettingsCursorShape::Bar => Self::Bar,
            SettingsCursorShape::Hollow => Self::HollowBlock,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Point {
    pub line: i32,
    pub column: usize,
}

impl Point {
    pub fn new(line: i32, column: usize) -> Self {
        Self { line, column }
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Range {
    start: Point,
    end: Point,
}

impl Range {
    pub fn new(start: Point, end: Point) -> Self {
        Self { start, end }
    }

    pub fn start(&self) -> Point {
        self.start
    }

    pub fn end(&self) -> Point {
        self.end
    }

    pub fn contains(&self, point: Point) -> bool {
        self.start <= point && point <= self.end
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SelectionRange {
    pub start: Point,
    pub end: Point,
    pub is_block: bool,
}

impl SelectionRange {
    pub fn point_range(self) -> Range {
        Range::new(self.start, self.end)
    }
}

/// Container for a visible Kitty graphics placement with RGBA8 pixels.
///
/// Positions are viewport-relative grid coordinates, negative when partially scrolled above the
/// viewport.
#[derive(Clone, Debug)]
pub struct ImagePlacement {
    pub image_id: u32,
    /// Changes whenever the image pixels are replaced, so callers can cache by `image_id`.
    pub generation: u64,
    pub viewport_column: i32,
    pub viewport_row: i32,
    /// Grid columns occupied by the placement.
    ///
    /// Cells round up from the pixel size, so renderers fill the grid cells to avoid a gap before
    /// the following text.
    pub grid_columns: u32,
    pub grid_rows: u32,
    /// Rendered size, which differs from the image size when the program scales the placement
    /// with `c=` or `r=` or crops it with a source rectangle.
    pub pixel_width: u32,
    pub pixel_height: u32,
    /// Size of the decoded image in `data`.
    pub image_width: u32,
    pub image_height: u32,
    /// Part of the image shown by the placement, in image pixels.
    pub source: Bounds<u32>,
    pub data: Arc<[u8]>,
}

// TODO: Un-pub
#[derive(Clone)]
pub struct Content {
    pub cells: Vec<IndexedCell>,
    pub mode: Modes,
    pub total_lines: usize,
    pub display_offset: usize,
    pub columns: usize,
    pub screen_lines: usize,
    selection_text: OnceCell<Option<String>>,
    pub selection: Option<SelectionRange>,
    pub cursor: Cursor,
    pub cursor_char: char,
    pub terminal_bounds: TerminalBounds,
    pub last_hovered_word: Option<HoveredWord>,
    pub grid_lines_change: GridLinesChange,
    pub scrolled_to_top: bool,
    pub scrolled_to_bottom: bool,
    pub bottom_row_occupied: bool,
    /// Kitty graphics placements visible in the viewport, always empty on Windows.
    pub images: Vec<ImagePlacement>,
    /// IDs of Kitty images that still have a placement anywhere, including off-screen.
    pub live_image_ids: HashSet<u32>,
}

#[derive(Debug, Default, Clone, Eq, PartialEq)]
pub enum GridLinesChange {
    #[default]
    Unchanged,
    Changed,
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub struct HoveredWord {
    pub word: String,
    pub word_match: Range,
    pub id: usize,
}

impl Default for Content {
    fn default() -> Self {
        Content {
            cells: Default::default(),
            mode: Default::default(),
            total_lines: Default::default(),
            display_offset: Default::default(),
            columns: Default::default(),
            screen_lines: Default::default(),
            selection_text: Default::default(),
            selection: Default::default(),
            cursor: Cursor {
                shape: CursorShape::Block,
                point: Point::new(0, 0),
            },
            cursor_char: Default::default(),
            terminal_bounds: Default::default(),
            last_hovered_word: None,
            grid_lines_change: Default::default(),
            scrolled_to_top: false,
            scrolled_to_bottom: false,
            bottom_row_occupied: false,
            images: Vec::new(),
            live_image_ids: HashSet::default(),
        }
    }
}

/// Returns the previously hovered word if it is still valid for `new`.
///
/// Shifts its line by the scroll delta when only the viewport moved.
fn adjusted_last_hovered_word(
    new: &Content,
    previous: &Content,
) -> (Option<HoveredWord>, GridLinesChange) {
    let grid_size_changed =
        new.columns != previous.columns || new.screen_lines != previous.screen_lines;

    let total_lines_delta = new.total_lines as i64 - previous.total_lines as i64;
    let display_offset_delta = new.display_offset as i64 - previous.display_offset as i64;
    let grid_visible_lines_changed = total_lines_delta != display_offset_delta;

    let grid_lines_change = if grid_size_changed || grid_visible_lines_changed {
        GridLinesChange::Changed
    } else {
        GridLinesChange::Unchanged
    };

    let hovered_word = if let Some(last_hovered_word) = previous.last_hovered_word.as_ref()
        && grid_lines_change == GridLinesChange::Unchanged
    {
        if total_lines_delta == 0 {
            // viewport and content are unchanged, so reuse the match.
            Some(last_hovered_word.clone())
        } else {
            // content changed but the viewport shifted equally, so shift the match lines.
            let mut adjusted_hovered_word = last_hovered_word.clone();
            adjusted_hovered_word.word_match = Range::new(
                Point::new(
                    last_hovered_word.word_match.start().line - display_offset_delta as i32,
                    last_hovered_word.word_match.start().column,
                ),
                Point::new(
                    last_hovered_word.word_match.end().line - display_offset_delta as i32,
                    last_hovered_word.word_match.end().column,
                ),
            );
            Some(adjusted_hovered_word)
        }
    } else {
        None
    };

    (hovered_word, grid_lines_change)
}

#[derive(PartialEq, Eq)]
enum SelectionPhase {
    Selecting,
    Ended,
}

#[cfg(test)]
mod domain_tests {
    use super::*;

    #[test]
    fn strip_ansi_text_removes_ansi_and_handles_carriage_returns() {
        let cases = [
            ("no escape codes here\n", "no escape codes here\n"),
            ("\x1b[31mhello\x1b[0m", "hello"),
            ("\x1b[1;32mfoo\x1b[0m bar", "foo bar"),
            ("progress 10%\rprogress 100%\n", "progress 100%\n"),
        ];

        for (input, expected) in cases {
            assert_eq!(strip_ansi_text(input.as_bytes()), expected);
        }
    }

    #[test]
    fn parse_ansi_text_records_foreground_and_background_spans() {
        let parsed = parse_ansi_text(b"\x1b[31mred\x1b[44mblue-bg\x1b[0mplain");

        assert_eq!(parsed.text, "redblue-bgplain");
        assert_eq!(
            parsed.foreground_spans,
            vec![
                (0..0, None),
                (0..10, Some(Color::Named(NamedColor::Red))),
                (10..15, None),
            ]
        );
        assert_eq!(
            parsed.background_spans,
            vec![
                (0..3, None),
                (3..10, Some(Color::Named(NamedColor::Blue))),
                (10..15, None),
            ]
        );
    }

    #[test]
    fn terminal_cell_clone_preserves_zerowidth() {
        let mut cell = Cell::default();
        cell.push_zerowidth('a');

        let clone = cell.clone();

        assert_eq!(clone.zerowidth(), Some(&['a'][..]));
    }
}

actions!(
    terminal,
    [
        /// Clears the terminal screen.
        Clear,
        /// Copies selected text to the clipboard.
        Copy,
        /// Pastes from the clipboard.
        Paste,
        /// Pastes the text from the clipboard.
        PasteText,
        /// Shows the character palette for special characters.
        ShowCharacterPalette,
        /// Scrolls up by one line.
        ScrollLineUp,
        /// Scrolls down by one line.
        ScrollLineDown,
        /// Scrolls up by one page.
        ScrollPageUp,
        /// Scrolls down by one page.
        ScrollPageDown,
        /// Scrolls to the top of the terminal buffer.
        ScrollToTop,
        /// Scrolls to the bottom of the terminal buffer.
        ScrollToBottom,
        /// Scrolls to the previous shell prompt, when the shell marks prompts with OSC 133.
        ScrollToPreviousPrompt,
        /// Scrolls to the next shell prompt, when the shell marks prompts with OSC 133.
        ScrollToNextPrompt,
        /// Toggles vi mode in the terminal.
        ToggleViMode,
        /// Selects all text in the terminal.
        SelectAll,
    ]
);

const DEBUG_TERMINAL_WIDTH: Pixels = px(500.);
const DEBUG_TERMINAL_HEIGHT: Pixels = px(30.);
const DEBUG_CELL_WIDTH: Pixels = px(5.);
const DEBUG_LINE_HEIGHT: Pixels = px(5.);

/// Inserts Zed-specific environment variables for terminal sessions.
/// Used by both local terminals and remote terminals (via SSH).
pub fn insert_zed_terminal_env(
    env: &mut HashMap<String, String>,
    version: &impl std::fmt::Display,
) {
    env.insert("ZED_TERM".to_string(), "true".to_string());
    env.insert("TERM_PROGRAM".to_string(), "zed".to_string());
    env.insert("TERM".to_string(), "xterm-256color".to_string());
    env.insert("COLORTERM".to_string(), "truecolor".to_string());
    env.insert("TERM_PROGRAM_VERSION".to_string(), version.to_string());
}

///Upward flowing events, for changing the title and such
/// Progress a program reports through ConEmu `OSC 9;4` sequences, shown on the terminal tab.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TerminalProgress {
    /// Percentage done.
    Normal(u8),
    Error(Option<u8>),
    Indeterminate,
    Paused(Option<u8>),
}

/// Time after the last progress report until the progress is cleared, in case the program that
/// reported it exited without removing it.
const PROGRESS_TIMEOUT: Duration = Duration::from_secs(15);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
    TitleChanged,
    BreadcrumbsChanged,
    OutputReplaced,
    CloseTerminal,
    Bell,
    Wakeup,
    BlinkChanged(bool),
    SelectionsChanged,
    NewNavigationTarget(Option<MaybeNavigationTarget>),
    Open(MaybeNavigationTarget),
    /// A program asked for a desktop notification with OSC 9 or OSC 777.
    Notification {
        title: Option<String>,
        body: String,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PathLikeTarget {
    /// File system path, absolute or relative, existing or not.
    /// Might have line and column number(s) attached as `file.rs:1:23`
    pub maybe_path: String,
    /// Current working directory of the terminal
    pub working_directory: Option<PathBuf>,
}

/// A string inside terminal, potentially useful as a URI that can be opened.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MaybeNavigationTarget {
    /// HTTP, git, etc. string determined by the `URL_REGEX` regex.
    Url(String),
    /// File system path, absolute or relative, existing or not.
    /// Might have line and column number(s) attached as `file.rs:1:23`
    PathLike(PathLikeTarget),
}

#[derive(Clone)]
enum InternalEvent {
    Resize(TerminalBounds),
    Clear,
    // FocusNextMatch,
    Scroll(Scroll),
    ScrollToPoint(Point),
    SetSelection(Option<Selection>),
    UpdateSelection(GpuiPoint<Pixels>),
    FindHyperlink(GpuiPoint<Pixels>, bool),
    ProcessHyperlink(HyperlinkMatch, bool),
    // Whether keep selection when copy
    Copy(Option<bool>),
    // Vi mode events
    ToggleViMode,
    ViMotion(ViMotion),
    MoveViCursorToPoint(Point),
}

#[derive(Clone)]
pub(crate) enum TerminalBackendEvent {
    Title(String),
    Bell,
    Exit,
    ChildExit(ExitStatus),
}

impl fmt::Debug for TerminalBackendEvent {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Title(title) => write!(f, "Title({title})"),
            Self::Bell => f.write_str("Bell"),
            Self::Exit => f.write_str("Exit"),
            Self::ChildExit(status) => write!(f, "ChildExit({status})"),
        }
    }
}

enum PtyEvent {
    Event(TerminalBackendEvent),
    /// Effects produced by the parser thread for a batch of PTY output.
    GhosttyPtyOutput {
        effects: Vec<ghostty::GhosttyEffect>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TerminalBounds {
    pub cell_width: Pixels,
    pub line_height: Pixels,
    pub bounds: Bounds<Pixels>,
}

impl TerminalBounds {
    pub fn new(line_height: Pixels, cell_width: Pixels, bounds: Bounds<Pixels>) -> Self {
        TerminalBounds {
            cell_width,
            line_height,
            bounds,
        }
    }

    pub fn num_lines(&self) -> usize {
        // Tolerance to prevent f32 precision from losing a row:
        // `N * line_height / line_height` can be N-epsilon, which floor()
        // would round down, pushing the first line into invisible scrollback.
        let raw = self.bounds.size.height / self.line_height;
        raw.next_up().floor() as usize
    }

    pub fn num_columns(&self) -> usize {
        let raw = self.bounds.size.width / self.cell_width;
        raw.next_up().floor() as usize
    }

    pub fn height(&self) -> Pixels {
        self.bounds.size.height
    }

    pub fn width(&self) -> Pixels {
        self.bounds.size.width
    }

    pub fn cell_width(&self) -> Pixels {
        self.cell_width
    }

    pub fn line_height(&self) -> Pixels {
        self.line_height
    }
}

impl Default for TerminalBounds {
    fn default() -> Self {
        TerminalBounds::new(
            DEBUG_LINE_HEIGHT,
            DEBUG_CELL_WIDTH,
            Bounds {
                origin: GpuiPoint::default(),
                size: Size {
                    width: DEBUG_TERMINAL_WIDTH,
                    height: DEBUG_TERMINAL_HEIGHT,
                },
            },
        )
    }
}

/// Creates the emulator of a display-only terminal, which has no PTY.
///
/// Construction only fails on allocation failure, which degrades to an inert terminal instead of
/// making display-only terminals fallible.
fn new_display_ghostty(
    terminal_bounds: TerminalBounds,
    scrolling_history: usize,
    cursor_shape: SettingsCursorShape,
    alternate_scroll: AlternateScroll,
) -> Option<Arc<parking_lot::Mutex<ghostty::GhosttyTerminal>>> {
    match ghostty::GhosttyTerminal::new(
        terminal_bounds.num_columns().max(1) as u16,
        terminal_bounds.num_lines().max(1) as u16,
        scrolling_history,
    ) {
        Ok(mut ghostty) => {
            if let Err(error) = ghostty.set_default_cursor_shape(cursor_shape.into()) {
                log::error!("failed to set ghostty default cursor shape: {error}");
            }
            if matches!(alternate_scroll, AlternateScroll::Off)
                && let Err(error) = ghostty.disable_alternate_scroll()
            {
                log::error!("failed to disable ghostty alternate scroll: {error}");
            }
            Some(Arc::new(parking_lot::Mutex::new(ghostty)))
        }
        Err(error) => {
            log::error!("failed to create ghostty terminal for display-only terminal: {error}");
            None
        }
    }
}

fn normalize_terminal_bounds(mut bounds: TerminalBounds) -> TerminalBounds {
    bounds.bounds.size.height = cmp::max(bounds.line_height, bounds.height());
    bounds.bounds.size.width = cmp::max(bounds.cell_width, bounds.width());
    bounds
}

#[derive(Error, Debug)]
pub struct TerminalError {
    pub directory: Option<PathBuf>,
    pub program: Option<String>,
    pub args: Option<Vec<String>>,
    pub title_override: Option<String>,
    pub source: std::io::Error,
}

impl TerminalError {
    fn fmt_directory(&self) -> String {
        self.directory
            .clone()
            .map(|path| {
                match path
                    .into_os_string()
                    .into_string()
                    .map_err(|os_str| format!("<non-utf8 path> {}", os_str.to_string_lossy()))
                {
                    Ok(s) => s,
                    Err(s) => s,
                }
            })
            .unwrap_or_else(|| "<none specified>".to_string())
    }

    fn fmt_shell(&self) -> String {
        if let Some(title_override) = &self.title_override {
            format!(
                "{} {} ({})",
                self.program.as_deref().unwrap_or("<system defined shell>"),
                self.args.as_ref().into_iter().flatten().format(" "),
                title_override
            )
        } else {
            format!(
                "{} {}",
                self.program.as_deref().unwrap_or("<system defined shell>"),
                self.args.as_ref().into_iter().flatten().format(" ")
            )
        }
    }
}

impl Display for TerminalError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let dir_string: String = self.fmt_directory();
        let shell = self.fmt_shell();

        write!(
            f,
            "Working directory: {} Shell command: `{}`, IOError: {}",
            dir_string, shell, self.source
        )
    }
}

// https://github.com/alacritty/alacritty/blob/cb3a79dbf6472740daca8440d5166c1d4af5029e/extra/man/alacritty.5.scd?plain=1#L207-L213
const DEFAULT_SCROLL_HISTORY_LINES: usize = 10_000;
pub const MAX_SCROLL_HISTORY_LINES: usize = 100_000;
static NEXT_INIT_COMMAND_STARTUP_MARKER_ID: AtomicU64 = AtomicU64::new(1);

const INIT_COMMAND_STARTUP_MARKER_PREFIX: &str = "__zed_init_command_ready_";
const INIT_COMMAND_STARTUP_MARKER_SUFFIX: &str = "__";
const INIT_COMMAND_STARTUP_MARKER_SEARCH_LINES: usize = 64;

fn init_command_startup_marker(marker_id: u64) -> String {
    format!("{INIT_COMMAND_STARTUP_MARKER_PREFIX}{marker_id}{INIT_COMMAND_STARTUP_MARKER_SUFFIX}")
}

fn init_command_startup_marker_command(shell_kind: ShellKind, marker_id: u64) -> String {
    // Split the marker across the command so its echo can't satisfy the
    // handshake; only the command's output contains the contiguous marker.
    match shell_kind {
        ShellKind::PowerShell | ShellKind::Pwsh => format!(
            "Write-Output ('{INIT_COMMAND_STARTUP_MARKER_PREFIX}' + '{marker_id}' + '{INIT_COMMAND_STARTUP_MARKER_SUFFIX}')"
        ),
        ShellKind::Cmd => {
            format!(
                "<nul set /p zed_init_ready={INIT_COMMAND_STARTUP_MARKER_PREFIX}&echo {marker_id}{INIT_COMMAND_STARTUP_MARKER_SUFFIX}"
            )
        }
        ShellKind::Nushell => {
            format!(
                "print $\"{INIT_COMMAND_STARTUP_MARKER_PREFIX}({marker_id}){INIT_COMMAND_STARTUP_MARKER_SUFFIX}\""
            )
        }
        ShellKind::Posix
        | ShellKind::Csh
        | ShellKind::Tcsh
        | ShellKind::Rc
        | ShellKind::Fish
        | ShellKind::Xonsh
        | ShellKind::Elvish => format!(
            "printf '%s%s%s\\n' {INIT_COMMAND_STARTUP_MARKER_PREFIX} {marker_id} {INIT_COMMAND_STARTUP_MARKER_SUFFIX}"
        ),
    }
}

/// Configures whether a terminal runs an interactive shell or a tracked task.
///
/// Task modes must be created with [`TerminalMode::task`] so their completion
/// sender and receiver remain paired.
pub struct TerminalMode(TerminalModeKind);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MouseInputMode {
    ReportToTerminal,
    LocalSelection,
}

enum TerminalModeKind {
    Interactive,
    InteractiveWithCompletion(Sender<Option<ExitStatus>>),
    Task {
        state: TaskState,
        completion_tx: Sender<Option<ExitStatus>>,
    },
}

impl TerminalMode {
    /// Creates a terminal for an interactive shell.
    pub fn interactive() -> Self {
        Self(TerminalModeKind::Interactive)
    }

    /// Creates an interactive terminal that reports when its shell exits.
    pub fn interactive_with_completion(completion_tx: Sender<Option<ExitStatus>>) -> Self {
        Self(TerminalModeKind::InteractiveWithCompletion(completion_tx))
    }

    /// Creates a running task terminal with an internally paired completion channel.
    pub fn task(spawned_task: SpawnInTerminal) -> Self {
        let (completion_tx, completion_rx) = async_channel::bounded(1);
        Self(TerminalModeKind::Task {
            state: TaskState {
                status: TaskStatus::Running,
                completion_rx,
                spawned_task,
            },
            completion_tx,
        })
    }
}

pub struct TerminalBuilder {
    terminal: Terminal,
    events_rx: UnboundedReceiver<PtyEvent>,
}

impl TerminalBuilder {
    pub fn new_display_only(
        cursor_shape: SettingsCursorShape,
        alternate_scroll: AlternateScroll,
        max_scroll_history_lines: Option<usize>,
        window_id: u64,
        background_executor: &BackgroundExecutor,
        path_style: PathStyle,
    ) -> TerminalBuilder {
        Self::new_display_only_with_bounds(
            cursor_shape,
            alternate_scroll,
            max_scroll_history_lines,
            window_id,
            background_executor,
            path_style,
            TerminalBounds::default(),
        )
    }

    pub fn new_display_only_with_bounds(
        cursor_shape: SettingsCursorShape,
        alternate_scroll: AlternateScroll,
        max_scroll_history_lines: Option<usize>,
        window_id: u64,
        background_executor: &BackgroundExecutor,
        path_style: PathStyle,
        terminal_bounds: TerminalBounds,
    ) -> TerminalBuilder {
        let terminal_bounds = normalize_terminal_bounds(terminal_bounds);

        let scrolling_history = max_scroll_history_lines
            .unwrap_or(DEFAULT_SCROLL_HISTORY_LINES)
            .min(MAX_SCROLL_HISTORY_LINES);

        let (_events_tx, events_rx) = unbounded();

        let ghostty = new_display_ghostty(
            terminal_bounds,
            scrolling_history,
            cursor_shape,
            alternate_scroll,
        );

        let terminal = Terminal {
            task: None,
            terminal_type: TerminalType::DisplayOnly,
            subprocess: None,
            completion_tx: None,
            ghostty,
            title_override: None,
            events: VecDeque::with_capacity(10),
            last_content: Content {
                terminal_bounds,
                ..Default::default()
            },
            last_mouse: None,
            mouse_down_position: None,
            matches: Vec::new(),

            selection_head: None,
            selection_anchor: None,
            breadcrumb_text: String::new(),
            scroll_px: px(0.),
            next_link_id: 0,
            selection_phase: SelectionPhase::Ended,
            hyperlink_regex_searches: RegexSearches::default(),
            vi_mode_enabled: false,
            is_remote_terminal: false,
            last_mouse_move_time: Instant::now(),
            last_hyperlink_search_position: None,
            mouse_down_hyperlink: None,
            #[cfg(windows)]
            shell_program: None,
            activation_script: Vec::new(),
            template: CopyTemplate {
                shell: Shell::System,
                env: HashMap::default(),
                cursor_shape,
                alternate_scroll,
                max_scroll_history_lines,
                path_hyperlink_regexes: Vec::default(),
                path_hyperlink_timeout: Duration::ZERO,
                window_id,
            },
            child_exited: None,
            exit_guard: None,
            keyboard_input_sent: false,
            init_command_startup_marker: None,
            init_command_startup_tx: None,
            event_loop_task: Task::ready(Ok(())),
            idle_compression_task: Task::ready(()),
            progress: None,
            progress_timeout_task: Task::ready(()),
            background_executor: background_executor.clone(),
            path_style,
            cwd_history: Vec::new(),
            pending_cwd_boundary: None,
            scrolling_history,
            #[cfg(any(test, feature = "test-support"))]
            input_log: Vec::new(),
            #[cfg(test)]
            suppress_hyperlink_throttle_once: false,
            #[cfg(any(test, feature = "test-support"))]
            pty_write_log: Default::default(),
        };

        TerminalBuilder {
            terminal,
            events_rx,
        }
    }

    pub fn new(
        working_directory: Option<PathBuf>,
        mode: TerminalMode,
        shell: Shell,
        mut env: HashMap<String, String>,
        cursor_shape: SettingsCursorShape,
        alternate_scroll: AlternateScroll,
        max_scroll_history_lines: Option<usize>,
        path_hyperlink_regexes: Vec<String>,
        path_hyperlink_timeout: Duration,
        is_remote_terminal: bool,
        window_id: u64,
        cx: &App,
        activation_script: Vec<String>,
        path_style: PathStyle,
    ) -> Task<Result<TerminalBuilder>> {
        let version = release_channel::AppVersion::global(cx);
        let background_executor = cx.background_executor().clone();
        // Headless hosts (e.g. the eval CLI) have no controlling TTY, so PTY
        // allocation / acquiring a controlling terminal fails with `ENOTTY`.
        // When set, run the command as a plain subprocess instead.
        let no_pty = HeadlessTerminal::is_enabled(cx);
        let fut = async move {
            let (task, completion_tx) = match mode.0 {
                TerminalModeKind::Interactive => (None, None),
                TerminalModeKind::InteractiveWithCompletion(completion_tx) => {
                    (None, Some(completion_tx))
                }
                TerminalModeKind::Task {
                    state,
                    completion_tx,
                } => (Some(state), Some(completion_tx)),
            };

            // Remove SHLVL so the spawned shell initializes it to 1, matching
            // the behavior of standalone terminal emulators like iTerm2/Kitty/Alacritty.
            env.remove("SHLVL");

            // If the parent environment doesn't have a locale set
            // (As is the case when launched from a .app on MacOS),
            // and the Project doesn't have a locale set, then
            // set a fallback for our child environment to use.
            if std::env::var("LANG").is_err() {
                env.entry("LANG".to_string())
                    .or_insert_with(|| "en_US.UTF-8".to_string());
            }

            insert_zed_terminal_env(&mut env, &version);

            #[derive(Default)]
            struct ShellParams {
                program: String,
                args: Option<Vec<String>>,
                title_override: Option<String>,
            }

            impl ShellParams {
                fn new(
                    program: String,
                    args: Option<Vec<String>>,
                    title_override: Option<String>,
                ) -> Self {
                    log::debug!("Using {program} as shell");
                    Self {
                        program,
                        args,
                        title_override,
                    }
                }
            }

            let shell_params = match shell.clone() {
                Shell::System => {
                    if cfg!(windows) {
                        Some(ShellParams::new(
                            util::shell::get_windows_system_shell(),
                            None,
                            None,
                        ))
                    } else {
                        None
                    }
                }
                Shell::Program(program) => Some(ShellParams::new(program, None, None)),
                Shell::WithArguments {
                    program,
                    args,
                    title_override,
                } => Some(ShellParams::new(program, Some(args), title_override)),
            };
            let terminal_title_override =
                shell_params.as_ref().and_then(|e| e.title_override.clone());

            #[cfg(windows)]
            let shell_program = shell_params.as_ref().map(|params| {
                use util::ResultExt;

                Self::resolve_path(&params.program)
                    .log_err()
                    .unwrap_or(params.program.clone())
            });

            // Note: when remoting, this shell_kind will scrutinize `ssh` or
            // `wsl.exe` as a shell and fall back to posix or powershell based on
            // the compilation target. This is fine right now due to the restricted
            // way we use the return value, but would become incorrect if we
            // supported remoting into windows.
            let shell_kind = shell.shell_kind(cfg!(windows));

            let scrolling_history = if task.is_some() {
                // Tasks like `cargo build --all` may produce a lot of output, ergo allow maximum scrolling.
                // After the task finishes, we do not allow appending to that terminal, so small tasks output should not
                // cause excessive memory usage over time.
                MAX_SCROLL_HISTORY_LINES
            } else {
                max_scroll_history_lines
                    .unwrap_or(DEFAULT_SCROLL_HISTORY_LINES)
                    .min(MAX_SCROLL_HISTORY_LINES)
            };
            //Spawn a task so the parser/PTY reader thread (or subprocess reader) can communicate with us
            //TODO: Remove with a bounded sender which can be dispatched on &self
            let (events_tx, events_rx) = unbounded();

            let mut command = if let Some(params) = shell_params.as_ref() {
                let mut command = portable_pty::CommandBuilder::new(&params.program);
                if let Some(args) = &params.args {
                    command.args(args);
                }
                command
            } else {
                ghostty::system_command()
            };
            if let Some(working_directory) = working_directory.as_ref() {
                command.cwd(working_directory);
            }
            command.env_remove("SHLVL");
            command.env("WINDOWID", window_id.to_string());
            command.env("ALACRITTY_WINDOW_ID", window_id.to_string());
            for (key, value) in &env {
                command.env(key, value);
            }

            let mut ghostty_terminal = ghostty::GhosttyTerminal::new(
                TerminalBounds::default().num_columns().max(1) as u16,
                TerminalBounds::default().num_lines().max(1) as u16,
                scrolling_history,
            )?;
            if let Err(error) = ghostty_terminal.set_default_cursor_shape(cursor_shape.into()) {
                log::error!("failed to set ghostty default cursor shape: {error}");
            }
            if matches!(alternate_scroll, AlternateScroll::Off)
                && let Err(error) = ghostty_terminal.disable_alternate_scroll()
            {
                log::error!("failed to disable ghostty alternate scroll: {error}");
            }
            let ghostty_terminal = Arc::new(parking_lot::Mutex::new(ghostty_terminal));

            // When `no_pty` is set (headless hosts), run the task as a plain
            // subprocess and pump its piped output into the same Ghostty
            // instance the PTY path would feed.
            let (terminal_type, subprocess) = if no_pty {
                let (program, args) = match &shell_params {
                    Some(params) => (
                        params.program.clone(),
                        params.args.clone().unwrap_or_default(),
                    ),
                    None => (util::shell::get_system_shell(), Vec::new()),
                };
                let subprocess = match spawn_task_subprocess(
                    program,
                    args,
                    env.clone(),
                    working_directory.clone(),
                    ghostty_terminal.clone(),
                    events_tx,
                    &background_executor,
                ) {
                    Ok(subprocess) => subprocess,
                    Err(error) => {
                        bail!(TerminalError {
                            directory: working_directory,
                            program: shell_params.as_ref().map(|params| params.program.clone()),
                            args: shell_params.as_ref().and_then(|params| params.args.clone()),
                            title_override: terminal_title_override,
                            source: std::io::Error::other(format!("{error:#}")),
                        });
                    }
                };
                (TerminalType::DisplayOnly, Some(subprocess))
            } else {
                let (pty_tx, pty_info) = match ghostty::spawn_pty(
                    command,
                    TerminalBounds::default(),
                    events_tx,
                    ghostty_terminal.clone(),
                ) {
                    Ok(result) => result,
                    Err(error) => {
                        bail!(TerminalError {
                            directory: working_directory,
                            program: shell_params.as_ref().map(|params| params.program.clone()),
                            args: shell_params.as_ref().and_then(|params| params.args.clone()),
                            title_override: terminal_title_override,
                            source: std::io::Error::other(error.to_string()),
                        });
                    }
                };

                let terminal_type = TerminalType::Pty {
                    resources: PtyResources::Active(pty_tx),
                    info: pty_info,
                };

                (terminal_type, None)
            };

            let no_task = task.is_none();
            let terminal = Terminal {
                task,
                terminal_type,
                subprocess,
                completion_tx,
                ghostty: Some(ghostty_terminal),
                title_override: terminal_title_override,
                events: VecDeque::with_capacity(10), //Should never get this high.
                last_content: Default::default(),
                last_mouse: None,
                mouse_down_position: None,
                matches: Vec::new(),

                selection_head: None,
                selection_anchor: None,
                breadcrumb_text: String::new(),
                scroll_px: px(0.),
                next_link_id: 0,
                selection_phase: SelectionPhase::Ended,
                hyperlink_regex_searches: RegexSearches::new(
                    &path_hyperlink_regexes,
                    path_hyperlink_timeout,
                ),
                vi_mode_enabled: false,
                is_remote_terminal,
                last_mouse_move_time: Instant::now(),
                last_hyperlink_search_position: None,
                mouse_down_hyperlink: None,
                #[cfg(windows)]
                shell_program,
                activation_script: activation_script.clone(),
                template: CopyTemplate {
                    shell,
                    env,
                    cursor_shape,
                    alternate_scroll,
                    max_scroll_history_lines,
                    path_hyperlink_regexes,
                    path_hyperlink_timeout,
                    window_id,
                },
                child_exited: None,
                exit_guard: None,
                keyboard_input_sent: false,
                init_command_startup_marker: None,
                init_command_startup_tx: None,
                event_loop_task: Task::ready(Ok(())),
                idle_compression_task: Task::ready(()),
                progress: None,
                progress_timeout_task: Task::ready(()),
                background_executor,
                path_style,
                cwd_history: if is_remote_terminal {
                    Vec::new()
                } else {
                    working_directory
                        .as_ref()
                        .map(|working_directory| {
                            vec![CwdHistoryEntry {
                                scrollback_position: i32::MIN,
                                working_directory: working_directory.clone(),
                            }]
                        })
                        .unwrap_or_default()
                },
                pending_cwd_boundary: None,
                scrolling_history,
                #[cfg(any(test, feature = "test-support"))]
                input_log: Vec::new(),
                #[cfg(test)]
                suppress_hyperlink_throttle_once: false,
                #[cfg(any(test, feature = "test-support"))]
                pty_write_log: Default::default(),
            };

            if !activation_script.is_empty() && no_task {
                for activation_script in activation_script {
                    terminal.write_to_pty(activation_script.into_bytes());
                    // Simulate enter key press
                    // NOTE(PowerShell): using `\r\n` will put PowerShell in a continuation mode (infamous >> character)
                    // and generally mess up the rendering.
                    terminal.write_to_pty(b"\x0d");
                }
                // In order to clear the screen at this point, we have two options:
                // 1. We can send a shell-specific command such as "clear" or "cls"
                // 2. We can "echo" a marker message that we will then catch when handling a Wakeup event
                //    and clear the screen using `terminal.clear()` method
                // We cannot issue a `terminal.clear()` command at this point as alacritty is evented
                // and while we have sent the activation script to the pty, it will be executed asynchronously.
                // Therefore, we somehow need to wait for the activation script to finish executing before we
                // can proceed with clearing the screen.
                terminal.write_to_pty(shell_kind.clear_screen_command().as_bytes());
                // Simulate enter key press
                terminal.write_to_pty(b"\x0d");
            }

            Ok(TerminalBuilder {
                terminal,
                events_rx,
            })
        };
        cx.background_spawn(fut)
    }

    pub fn subscribe(mut self, cx: &Context<Terminal>) -> Terminal {
        if self.terminal.ghostty.is_some() {
            log::info!("terminal: ghostty PTY backend active");
        }
        self.terminal.sync_ghostty_theme_colors(cx);

        //Event loop
        self.terminal.event_loop_task = cx.spawn(async move |terminal, cx| {
            while let Some(event) = self.events_rx.next().await {
                let mut events = vec![event];
                while let Ok(next_event) = self.events_rx.try_recv() {
                    events.push(next_event);
                    if events.len() >= 100 {
                        break;
                    }
                }

                terminal.update(cx, |this, cx| {
                    this.process_events(events, cx);
                })?;
                yield_now().await;
            }
            anyhow::Ok(())
        });
        self.terminal
    }

    #[cfg(windows)]
    fn resolve_path(path: &str) -> Result<String> {
        use windows::Win32::Storage::FileSystem::SearchPathW;
        use windows::core::HSTRING;

        let path = if path.starts_with(r"\\?\") || !path.contains(&['/', '\\']) {
            path.to_string()
        } else {
            r"\\?\".to_string() + path
        };

        let required_length = unsafe { SearchPathW(None, &HSTRING::from(&path), None, None, None) };
        let mut buf = vec![0u16; required_length as usize];
        let size = unsafe { SearchPathW(None, &HSTRING::from(&path), None, Some(&mut buf), None) };

        Ok(String::from_utf16(&buf[..size as usize])?)
    }
}

/// Separates retained PTY process metadata from resources needed only while
/// the terminal is live.
enum PtyResources {
    Active(PtySender),
    Released,
}

enum TerminalType {
    Pty {
        resources: PtyResources,
        info: Arc<PtyProcessInfo>,
    },
    DisplayOnly,
}

pub struct Terminal {
    terminal_type: TerminalType,
    /// Set for non-PTY terminals (see [`HeadlessTerminal`]); owns the spawned
    /// subprocess and the task pumping its output into the grid.
    subprocess: Option<SubprocessHandle>,
    completion_tx: Option<Sender<Option<ExitStatus>>>,
    /// Ghostty terminal driving rendering, selection, search, and the PTY connection.
    ///
    /// `None` only if construction of a display-only terminal failed.
    ghostty: Option<Arc<parking_lot::Mutex<ghostty::GhosttyTerminal>>>,
    events: VecDeque<InternalEvent>,
    /// This is only used for mouse mode cell change detection
    last_mouse: Option<(Point, SelectionSide)>,
    /// Window-relative position of the most recent left mouse-down. Used to
    /// apply a drag threshold before starting a selection (see #58970).
    mouse_down_position: Option<GpuiPoint<Pixels>>,
    pub matches: Vec<Range>,
    pub last_content: Content,
    pub selection_head: Option<Point>,
    /// Type and anchor of the active selection, used to extend it on drag.
    ///
    /// `Simple` moves the endpoint, while `Semantic` and `Lines` re-derive boundaries from the
    /// anchor on every update.
    selection_anchor: Option<(SelectionType, Point)>,

    pub breadcrumb_text: String,
    title_override: Option<String>,
    scroll_px: Pixels,
    next_link_id: usize,
    selection_phase: SelectionPhase,
    hyperlink_regex_searches: RegexSearches,
    task: Option<TaskState>,
    vi_mode_enabled: bool,
    is_remote_terminal: bool,
    last_mouse_move_time: Instant,
    last_hyperlink_search_position: Option<GpuiPoint<Pixels>>,
    mouse_down_hyperlink: Option<HyperlinkMatch>,
    #[cfg(windows)]
    shell_program: Option<String>,
    template: CopyTemplate,
    activation_script: Vec<String>,
    child_exited: Option<ExitStatus>,
    exit_guard: Option<Box<dyn Any + Send>>,
    keyboard_input_sent: bool,
    init_command_startup_marker: Option<String>,
    init_command_startup_tx: Option<Sender<()>>,
    event_loop_task: Task<Result<(), anyhow::Error>>,
    /// Compresses the scrollback once output goes idle; replaced after every output batch.
    idle_compression_task: Task<()>,
    progress: Option<TerminalProgress>,
    /// Clears `progress` after [`PROGRESS_TIMEOUT`] without reports.
    progress_timeout_task: Task<()>,
    background_executor: BackgroundExecutor,
    path_style: PathStyle,
    cwd_history: Vec<CwdHistoryEntry>,
    pending_cwd_boundary: Option<i32>,
    /// Scrollback cap Ghostty was constructed with.
    ///
    /// Tells `cwd_at_line` whether evictions may have invalidated recorded row offsets.
    scrolling_history: usize,
    #[cfg(any(test, feature = "test-support"))]
    input_log: Vec<Vec<u8>>,
    #[cfg(test)]
    suppress_hyperlink_throttle_once: bool,
    #[cfg(any(test, feature = "test-support"))]
    pty_write_log: std::cell::RefCell<Vec<Vec<u8>>>,
}

/// Container for a working directory recorded at a scrollback position.
///
/// Lets hyperlinks in old output resolve against the directory current at that time.
#[derive(Clone, Debug, Eq, PartialEq)]
struct CwdHistoryEntry {
    /// Absolute row offset (`history_size + line`) in the retained scrollback.
    scrollback_position: i32,
    working_directory: PathBuf,
}

struct CopyTemplate {
    shell: Shell,
    env: HashMap<String, String>,
    cursor_shape: SettingsCursorShape,
    alternate_scroll: AlternateScroll,
    max_scroll_history_lines: Option<usize>,
    path_hyperlink_regexes: Vec<String>,
    path_hyperlink_timeout: Duration,
    window_id: u64,
}

/// Runtime state for a task-backed terminal.
#[derive(Debug)]
pub struct TaskState {
    pub status: TaskStatus,
    /// Kept private so it can only be paired by [`TerminalMode::task`] with the
    /// sender that reports this task's completion.
    completion_rx: Receiver<Option<ExitStatus>>,
    pub spawned_task: SpawnInTerminal,
}

/// A status of the current terminal tab's task.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TaskStatus {
    /// The task had been started, but got cancelled or somehow otherwise it did not
    /// report its exit code before the terminal event loop was shut down.
    Unknown,
    /// The task is started and running currently.
    Running,
    /// After the start, the task stopped running and reported its error code back.
    Completed { success: bool },
}

impl TaskStatus {
    fn register_terminal_exit(&mut self) {
        if self == &Self::Running {
            *self = Self::Unknown;
        }
    }

    fn register_task_exit(&mut self, error_code: i32) {
        *self = TaskStatus::Completed {
            success: error_code == 0,
        };
    }
}

const FIND_HYPERLINK_THROTTLE_PX: Pixels = px(5.0);
const FIND_HYPERLINK_THROTTLE: Duration = Duration::from_millis(100);

/// Minimum pointer movement before a left click begins a selection. This keeps
/// a click that jitters by a pixel or two (such as the window-focusing click)
/// from starting a selection and, with `copy_on_select` enabled, clobbering the
/// clipboard. Mirrors the drag threshold used by gpui's `div` element.
const SELECTION_DRAG_THRESHOLD: f64 = 2.0;

impl Terminal {
    fn process_pty_event(&mut self, event: PtyEvent, cx: &mut Context<Self>) {
        match event {
            PtyEvent::Event(event) => self.process_event(event, cx),
            PtyEvent::GhosttyPtyOutput { effects } => {
                self.process_ghostty_pty_output(effects, cx);
            }
        }
    }

    /// Processes queued events, coalescing consecutive `GhosttyPtyOutput` effects.
    fn process_events(
        &mut self,
        events: impl IntoIterator<Item = PtyEvent>,
        cx: &mut Context<Self>,
    ) {
        let mut pending_ghostty_output = None;

        for event in events {
            match event {
                PtyEvent::GhosttyPtyOutput { effects } => {
                    pending_ghostty_output
                        .get_or_insert_with(Vec::new)
                        .extend(effects);
                }
                event => {
                    self.flush_pending_ghostty_output(&mut pending_ghostty_output, cx);
                    self.process_pty_event(event, cx);
                }
            }
        }

        self.flush_pending_ghostty_output(&mut pending_ghostty_output, cx);
    }

    fn flush_pending_ghostty_output(
        &mut self,
        pending_output: &mut Option<Vec<ghostty::GhosttyEffect>>,
        cx: &mut Context<Self>,
    ) {
        let Some(effects) = pending_output.take() else {
            return;
        };
        self.process_ghostty_pty_output(effects, cx);
    }

    /// Dispatches effects accumulated by the PTY parser thread.
    fn process_ghostty_pty_output(
        &mut self,
        effects: Vec<ghostty::GhosttyEffect>,
        cx: &mut Context<Self>,
    ) {
        self.process_ghostty_effects(effects, cx);
        self.schedule_idle_compression();

        cx.emit(Event::Wakeup);
        if let TerminalType::Pty { info, .. } = &self.terminal_type {
            info.emit_title_changed_if_changed(cx);
        }
    }

    /// Compresses the scrollback after [`ghostty::IDLE_COMPRESSION_DELAY`] without output.
    ///
    /// Large outputs, such as a linter reporting tens of thousands of lines, otherwise keep
    /// their full uncompressed scrollback in memory for as long as the terminal lives.
    fn schedule_idle_compression(&mut self) {
        self.idle_compression_task =
            self.compress_scrollback_after(ghostty::IDLE_COMPRESSION_DELAY);
    }

    /// Compresses the scrollback right away, for output that is known to be final.
    pub fn shrink_to_used(&mut self) {
        self.idle_compression_task = self.compress_scrollback_after(Duration::ZERO);
    }

    fn compress_scrollback_after(&self, delay: Duration) -> Task<()> {
        let Some(ghostty) = self.ghostty.clone() else {
            return Task::ready(());
        };
        let executor = self.background_executor.clone();
        self.background_executor.spawn(async move {
            if !delay.is_zero() {
                executor.timer(delay).await;
            }
            // steps release the lock in between, so output and rendering never wait long.
            loop {
                match ghostty.lock().compress_idle_step() {
                    Ok(true) => {}
                    Ok(false) => break,
                    Err(error) => {
                        log::debug!("failed to compress ghostty scrollback: {error}");
                        break;
                    }
                }
            }
        })
    }

    fn process_ghostty_effects(
        &mut self,
        effects: Vec<ghostty::GhosttyEffect>,
        cx: &mut Context<Self>,
    ) {
        for effect in effects {
            match effect {
                ghostty::GhosttyEffect::PtyWrite(bytes) => self.write_to_pty(bytes),
                ghostty::GhosttyEffect::Bell => self.process_event(TerminalBackendEvent::Bell, cx),
                ghostty::GhosttyEffect::TitleChanged(title) => {
                    self.process_event(TerminalBackendEvent::Title(title), cx)
                }
                ghostty::GhosttyEffect::ClipboardStore(data) => {
                    cx.write_to_clipboard(ClipboardItem::new_string(data));
                }
                ghostty::GhosttyEffect::Progress(progress) => self.set_progress(progress, cx),
                ghostty::GhosttyEffect::Notification { title, body } => {
                    cx.emit(Event::Notification { title, body });
                }
            }
        }
    }

    pub fn progress(&self) -> Option<TerminalProgress> {
        self.progress
    }

    fn set_progress(&mut self, progress: Option<TerminalProgress>, cx: &mut Context<Self>) {
        self.progress_timeout_task = if progress.is_some() {
            cx.spawn(async move |this, cx| {
                cx.background_executor().timer(PROGRESS_TIMEOUT).await;
                this.update(cx, |this, cx| this.set_progress(None, cx)).ok();
            })
        } else {
            Task::ready(())
        };
        if self.progress != progress {
            self.progress = progress;
            cx.emit(Event::TitleChanged);
        }
    }

    fn process_event(&mut self, event: TerminalBackendEvent, cx: &mut Context<Self>) {
        match event {
            TerminalBackendEvent::Title(title) => {
                // ignore default shell program title change as windows always sends those events
                // and it would end up showing the shell executable path in breadcrumbs
                #[cfg(windows)]
                if self
                    .shell_program
                    .as_ref()
                    .map(|e| *e == title)
                    .unwrap_or(false)
                {
                    return;
                }

                self.breadcrumb_text = title;
                cx.emit(Event::BreadcrumbsChanged);
            }
            TerminalBackendEvent::Bell => {
                cx.emit(Event::Bell);
            }
            TerminalBackendEvent::Exit => self.register_task_finished(None, cx),
            TerminalBackendEvent::ChildExit(exit_status) => {
                self.register_task_finished(Some(exit_status), cx);
            }
        }
    }

    pub fn selection_started(&self) -> bool {
        self.selection_phase == SelectionPhase::Selecting
    }

    fn process_terminal_event(
        &mut self,
        event: &InternalEvent,
        mode: MouseInputMode,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        match event {
            &InternalEvent::Resize(new_bounds) => {
                let new_bounds = normalize_terminal_bounds(new_bounds);
                trace!("Resizing: new_bounds={new_bounds:?}");

                let columns_changed =
                    self.last_content.terminal_bounds.num_columns() != new_bounds.num_columns();
                self.last_content.terminal_bounds = new_bounds;

                if let TerminalType::Pty {
                    resources: PtyResources::Active(pty_tx),
                    ..
                } = &self.terminal_type
                {
                    pty_tx.resize(new_bounds);
                }

                if let Some(ghostty) = self.ghostty.as_ref()
                    && let Err(error) = ghostty.lock().resize(new_bounds)
                {
                    log::error!("failed to resize ghostty terminal: {error}");
                }
                if columns_changed {
                    // column changes reflow the grid and invalidate recorded offsets.
                    self.reset_cwd_history();
                }

                // If there are matches we need to emit a wake up event to
                // invalidate the matches and recalculate their locations
                // in the new terminal layout
                if !self.matches.is_empty() {
                    cx.emit(Event::Wakeup);
                }
            }
            InternalEvent::Clear => {
                trace!("Clearing");
                if let Some(ghostty) = self.ghostty.as_ref() {
                    let effects = {
                        let mut ghostty = ghostty.lock();
                        ghostty.clear();
                        ghostty.take_effects()
                    };
                    self.process_ghostty_effects(effects, cx);
                }
                self.reset_cwd_history();
                cx.emit(Event::Wakeup);
            }
            InternalEvent::Scroll(scroll) => {
                trace!("Scrolling: scroll={scroll:?}");
                let Some(ghostty) = self.ghostty.clone() else {
                    return;
                };
                let viewport_rows = ghostty.lock().rows().unwrap_or(0) as usize;
                ghostty
                    .lock()
                    .scroll_viewport(ghostty::ghostty_scroll(*scroll, viewport_rows));
                self.refresh_hovered_word(mode, window, cx);

                if self.vi_mode_enabled {
                    let mut ghostty = ghostty.lock();
                    match ghostty.update_vi_cursor_for_scroll(*scroll) {
                        Ok(Some(point)) => match ghostty.update_selection(point) {
                            Ok(true) => {
                                #[cfg(any(target_os = "linux", target_os = "freebsd"))]
                                if let Ok(Some(selection_text)) = ghostty.selection_text() {
                                    cx.write_to_primary(ClipboardItem::new_string(selection_text));
                                }
                                self.selection_head = Some(point);
                                cx.emit(Event::SelectionsChanged)
                            }
                            Ok(false) => {}
                            Err(error) => {
                                log::error!(
                                    "failed to extend ghostty selection to vi cursor: {error}"
                                );
                            }
                        },
                        Ok(None) => {}
                        Err(error) => {
                            log::error!("failed to update ghostty vi cursor for scroll: {error}");
                        }
                    }
                }
            }
            InternalEvent::SetSelection(selection) => {
                trace!("Setting selection: selection={selection:?}");
                self.selection_anchor = selection.as_ref().map(|s| (s.ty, s.start.point));

                if let Some(ghostty) = self.ghostty.as_ref() {
                    let mut ghostty = ghostty.lock();
                    let result = match selection {
                        None => ghostty.set_selection(None),
                        Some(selection) => match selection.ty {
                            SelectionType::Simple => ghostty.set_selection(Some(SelectionRange {
                                start: selection.start.point,
                                end: selection.end.point,
                                is_block: false,
                            })),
                            SelectionType::Semantic => {
                                ghostty.select_word_at(selection.start.point).map(|_| ())
                            }
                            SelectionType::Lines => {
                                ghostty.select_line_at(selection.start.point).map(|_| ())
                            }
                        },
                    };
                    if let Err(error) = result {
                        log::error!("failed to set ghostty selection: {error}");
                    }

                    #[cfg(any(target_os = "linux", target_os = "freebsd"))]
                    if let Ok(Some(selection_text)) = ghostty.selection_text() {
                        cx.write_to_primary(ClipboardItem::new_string(selection_text));
                    }
                }

                if let Some(selection) = selection {
                    self.selection_head = Some(selection.head);
                }
                cx.emit(Event::SelectionsChanged)
            }
            InternalEvent::UpdateSelection(position) => {
                trace!("Updating selection: position={position:?}");
                let (point, _side) = grid_point_and_side(
                    *position,
                    self.last_content.terminal_bounds,
                    self.last_content.display_offset,
                );

                let updated = if let Some(ghostty) = self.ghostty.as_ref() {
                    let mut ghostty = ghostty.lock();
                    let result = match self.selection_anchor {
                        None => Ok(false),
                        Some((SelectionType::Simple, _)) => ghostty.update_selection(point),
                        Some((SelectionType::Semantic, anchor)) => ghostty
                            .select_word_range(anchor, point)
                            .map(|range| range.is_some()),
                        Some((SelectionType::Lines, anchor)) => ghostty
                            .select_line_range(anchor, point)
                            .map(|range| range.is_some()),
                    };
                    match result {
                        Ok(updated) => {
                            #[cfg(any(target_os = "linux", target_os = "freebsd"))]
                            if updated && let Ok(Some(selection_text)) = ghostty.selection_text() {
                                cx.write_to_primary(ClipboardItem::new_string(selection_text));
                            }
                            updated
                        }
                        Err(error) => {
                            log::error!("failed to update ghostty selection: {error}");
                            false
                        }
                    }
                } else {
                    false
                };

                if updated {
                    self.selection_head = Some(point);
                    cx.emit(Event::SelectionsChanged)
                }
            }

            InternalEvent::Copy(keep_selection) => {
                trace!("Copying selection: keep_selection={keep_selection:?}");
                let text = if let Some(ghostty) = self.ghostty.as_ref() {
                    match ghostty.lock().selection_text() {
                        Ok(text) => text,
                        Err(error) => {
                            log::error!("failed to read ghostty selection text: {error}");
                            None
                        }
                    }
                } else {
                    None
                };
                if let Some(txt) = text {
                    cx.write_to_clipboard(ClipboardItem::new_string(txt));
                    if !keep_selection.unwrap_or_else(|| {
                        let settings = TerminalSettings::get_global(cx);
                        settings.keep_selection_on_copy
                    }) {
                        self.events.push_back(InternalEvent::SetSelection(None));
                    }
                }
            }
            InternalEvent::ScrollToPoint(point) => {
                trace!("Scrolling to point: point={point:?}");
                if let Some(ghostty) = self.ghostty.as_ref()
                    && let Err(error) = ghostty.lock().scroll_viewport_to_reveal(*point)
                {
                    log::error!("failed to scroll ghostty viewport to reveal point: {error}");
                }
                self.refresh_hovered_word(mode, window, cx);
            }
            InternalEvent::MoveViCursorToPoint(point) => {
                trace!("Move vi cursor to point: point={point:?}");
                if let Some(ghostty) = self.ghostty.as_ref()
                    && let Err(error) = ghostty.lock().vi_goto_point(*point)
                {
                    log::error!("failed to move ghostty vi cursor: {error}");
                }
                self.refresh_hovered_word(mode, window, cx);
            }
            InternalEvent::ToggleViMode => {
                trace!("Toggling vi mode");
                self.vi_mode_enabled = !self.vi_mode_enabled;
                if let Some(ghostty) = self.ghostty.as_ref()
                    && let Err(error) = ghostty.lock().toggle_vi_mode()
                {
                    log::error!("failed to toggle ghostty vi mode: {error}");
                }
            }
            InternalEvent::ViMotion(motion) => {
                trace!("Performing vi motion: motion={motion:?}");
                if let Some(ghostty) = self.ghostty.as_ref()
                    && let Err(error) = ghostty.lock().vi_motion(*motion)
                {
                    log::error!("failed to perform ghostty vi motion: {error}");
                }
            }
            InternalEvent::FindHyperlink(position, open) => {
                trace!("Finding hyperlink at position: position={position:?}, open={open:?}");

                let hyperlink = if let Some(ghostty) = self.ghostty.as_ref() {
                    // read the live display offset, since `last_content` may predate a scroll
                    // processed earlier in this `sync`.
                    let display_offset = ghostty
                        .lock()
                        .alacritty_style_display_offset()
                        .unwrap_or(self.last_content.display_offset);
                    let point =
                        grid_point(*position, self.last_content.terminal_bounds, display_offset);
                    match ghostty.lock().hyperlink_at(
                        point,
                        &GHOSTTY_URL_REGEX,
                        self.hyperlink_regex_searches
                            .compiled_path_hyperlink_regexes(),
                        self.hyperlink_regex_searches.path_hyperlink_timeout(),
                    ) {
                        Ok(Some((text, is_url, range))) => Some(normalize_hyperlink_match(
                            text,
                            is_url,
                            range,
                            self.path_style,
                        )),
                        Ok(None) => None,
                        Err(error) => {
                            log::error!("failed to find ghostty hyperlink: {error}");
                            None
                        }
                    }
                } else {
                    None
                };

                match hyperlink {
                    Some(hyperlink) => {
                        self.process_hyperlink(hyperlink, *open, cx);
                    }
                    None => {
                        self.clear_hyperlink(cx);
                    }
                }
            }
            InternalEvent::ProcessHyperlink(hyperlink, open) => {
                self.process_hyperlink(hyperlink.clone(), *open, cx);
            }
        }
    }

    fn process_hyperlink(&mut self, hyperlink: HyperlinkMatch, open: bool, cx: &mut Context<Self>) {
        let HyperlinkMatch {
            text: maybe_url_or_path,
            is_url,
            range,
        } = hyperlink;
        let prev_hovered_word = self.last_content.last_hovered_word.take();
        let history_size = self.total_lines().saturating_sub(self.viewport_lines());
        let working_directory = self.cwd_at_line(range.start().line, history_size);

        let target = if is_url {
            if let Some(path) = maybe_url_or_path.strip_prefix("file://") {
                let decoded_path = urlencoding::decode(path)
                    .map(|decoded| decoded.into_owned())
                    .unwrap_or(path.to_owned());

                MaybeNavigationTarget::PathLike(PathLikeTarget {
                    maybe_path: decoded_path,
                    working_directory,
                })
            } else {
                MaybeNavigationTarget::Url(maybe_url_or_path.clone())
            }
        } else {
            MaybeNavigationTarget::PathLike(PathLikeTarget {
                maybe_path: maybe_url_or_path.clone(),
                working_directory,
            })
        };

        if open {
            cx.emit(Event::Open(target));
        } else {
            self.update_selected_word(prev_hovered_word, range, maybe_url_or_path, target, cx);
        }
    }

    fn clear_hyperlink(&mut self, cx: &mut Context<Self>) {
        if self.last_content.last_hovered_word.take().is_some() {
            cx.emit(Event::NewNavigationTarget(None));
        }
    }

    /// Returns the URL at a window position, like a hovered link but without the modifier key.
    pub fn url_at_position(&mut self, position: GpuiPoint<Pixels>) -> Option<String> {
        if !self.last_content.terminal_bounds.bounds.contains(&position) {
            return None;
        }
        let point = grid_point(
            position,
            self.last_content.terminal_bounds,
            self.last_content.display_offset,
        );
        let hyperlink = self.find_hyperlink_at_point(point)?;
        (hyperlink.is_url && !hyperlink.text.starts_with("file://")).then_some(hyperlink.text)
    }

    fn find_hyperlink_at_point(&mut self, point: Point) -> Option<HyperlinkMatch> {
        let ghostty = self.ghostty.as_ref()?;
        match ghostty.lock().hyperlink_at(
            point,
            &GHOSTTY_URL_REGEX,
            self.hyperlink_regex_searches
                .compiled_path_hyperlink_regexes(),
            self.hyperlink_regex_searches.path_hyperlink_timeout(),
        ) {
            Ok(Some((text, is_url, range))) => Some(normalize_hyperlink_match(
                text,
                is_url,
                range,
                self.path_style,
            )),
            Ok(None) => None,
            Err(error) => {
                log::error!("failed to find ghostty hyperlink: {error}");
                None
            }
        }
    }

    fn update_selected_word(
        &mut self,
        prev_word: Option<HoveredWord>,
        word_match: Range,
        word: String,
        navigation_target: MaybeNavigationTarget,
        cx: &mut Context<Self>,
    ) {
        if let Some(prev_word) = prev_word
            && prev_word.word == word
            && prev_word.word_match == word_match
        {
            self.last_content.last_hovered_word = Some(prev_word);
            return;
        }

        self.last_content.last_hovered_word = Some(HoveredWord {
            word,
            word_match,
            id: self.next_link_id(),
        });
        cx.emit(Event::NewNavigationTarget(Some(navigation_target)));
        cx.notify()
    }

    fn next_link_id(&mut self) -> usize {
        let res = self.next_link_id;
        self.next_link_id = self.next_link_id.wrapping_add(1);
        res
    }

    pub fn last_content(&self) -> &Content {
        &self.last_content
    }

    /// The selected text as of the first call after the latest sync, which locks the terminal.
    /// Sync doesn't build it, since copying a large selection on every frame is slow.
    pub fn selection_text(&self) -> Option<&str> {
        self.last_content
            .selection_text
            .get_or_init(|| {
                self.last_content.selection?;
                let ghostty = self.ghostty.as_ref()?;
                match ghostty.lock().selection_text() {
                    Ok(text) => text,
                    Err(error) => {
                        log::error!("failed to read ghostty selection text: {error}");
                        None
                    }
                }
            })
            .as_deref()
    }

    pub fn set_cursor_shape(&mut self, cursor_shape: SettingsCursorShape) {
        let Some(ghostty) = self.ghostty.as_ref() else {
            return;
        };
        if let Err(error) = ghostty.lock().set_default_cursor_shape(cursor_shape.into()) {
            log::error!("failed to set ghostty default cursor shape: {error}");
        }
    }

    /// Sets the default Ghostty colors from the active theme, so Ghostty can answer color
    /// queries.
    ///
    /// Does nothing without an initialized theme, as in most unit tests.
    pub fn sync_ghostty_theme_colors(&mut self, cx: &App) {
        let Some(ghostty) = self.ghostty.as_ref() else {
            return;
        };
        if !cx.has_global::<theme::GlobalTheme>() {
            return;
        }
        let theme = cx.theme().as_ref();
        let foreground = to_vte_rgb(get_color_at_index(256, theme));
        let background = to_vte_rgb(get_color_at_index(257, theme));
        let cursor = to_vte_rgb(get_color_at_index(258, theme));
        let mut palette = [Rgb { r: 0, g: 0, b: 0 }; 256];
        for (index, color) in palette.iter_mut().enumerate() {
            *color = to_vte_rgb(get_color_at_index(index, theme));
        }
        let color_scheme = if theme.appearance().is_light() {
            libghostty_vt::terminal::ColorScheme::Light
        } else {
            libghostty_vt::terminal::ColorScheme::Dark
        };
        let mut ghostty = ghostty.lock();
        if let Err(error) =
            ghostty.set_default_theme_colors(foreground, background, cursor, palette)
        {
            log::error!("failed to sync ghostty default theme colors: {error}");
        }
        if let Err(error) = ghostty.set_color_scheme(color_scheme) {
            log::error!("failed to sync ghostty color scheme: {error}");
        }
    }

    /// Normalizes line endings so text captured outside a PTY starts each line at column zero.
    ///
    /// Safe for chunked streams: a CRLF split across calls gains a second CR, which has no effect.
    pub fn write_output(&mut self, bytes: &[u8], cx: &mut Context<Self>) {
        let mut previous_byte_was_cr = false;
        let converted = convert_lf_to_crlf(bytes, &mut previous_byte_was_cr);
        // no PTY thread drives this path, so bytes are written synchronously.
        if let Some(ghostty) = self.ghostty.clone() {
            let mut ghostty_guard = ghostty.lock();
            ghostty_guard.write(&converted);
            // drain effects here, since no parser wakeup processes them for this path. Clipboard
            // writes and notifications are dropped, since agent and REPL output must not overwrite
            // the clipboard or reach the desktop.
            let effects = ghostty_guard
                .take_effects()
                .into_iter()
                .filter(|effect| {
                    !matches!(
                        effect,
                        ghostty::GhosttyEffect::ClipboardStore(_)
                            | ghostty::GhosttyEffect::Notification { .. }
                    )
                })
                .collect();
            drop(ghostty_guard);
            self.process_ghostty_effects(effects, cx);
            self.schedule_idle_compression();
        }

        self.detect_init_command_startup_marker();
        cx.emit(Event::Wakeup);
    }

    /// Replaces all display-only output while retaining the terminal entity and its dimensions.
    pub fn replace_display_output(&mut self, bytes: &[u8], cx: &mut Context<Self>) -> Result<()> {
        if !matches!(self.terminal_type, TerminalType::DisplayOnly) || self.subprocess.is_some() {
            bail!("cannot replace output of a process-backed terminal");
        }
        let bounds = self.last_content.terminal_bounds;
        let Some(ghostty) = new_display_ghostty(
            bounds,
            self.scrolling_history,
            self.template.cursor_shape,
            self.template.alternate_scroll,
        ) else {
            bail!("failed to create a terminal for the replaced output");
        };
        self.ghostty = Some(ghostty);
        self.idle_compression_task = Task::ready(());
        self.set_progress(None, cx);
        // The new emulator already has the latest requested size; older resizes can truncate it.
        self.events.clear();
        self.last_content = Content {
            terminal_bounds: bounds,
            ..Default::default()
        };
        self.last_mouse = None;
        self.mouse_down_position = None;
        self.matches.clear();
        self.selection_head = None;
        self.selection_anchor = None;
        self.breadcrumb_text.clear();
        self.scroll_px = px(0.);
        self.next_link_id = 0;
        self.selection_phase = SelectionPhase::Ended;
        self.hyperlink_regex_searches = RegexSearches::new(
            &self.template.path_hyperlink_regexes,
            self.template.path_hyperlink_timeout,
        );
        self.vi_mode_enabled = false;
        self.last_hyperlink_search_position = None;
        self.mouse_down_hyperlink = None;
        self.cwd_history.clear();
        self.pending_cwd_boundary = None;
        self.write_output(bytes, cx);
        cx.emit(Event::BreadcrumbsChanged);
        cx.emit(Event::NewNavigationTarget(None));
        cx.emit(Event::OutputReplaced);
        Ok(())
    }

    pub fn total_lines(&self) -> usize {
        let Some(ghostty) = self.ghostty.as_ref() else {
            return 0;
        };
        match ghostty.lock().total_lines() {
            Ok(total) => total,
            Err(error) => {
                log::error!("failed to read ghostty total line count: {error}");
                0
            }
        }
    }

    pub fn viewport_lines(&self) -> usize {
        let Some(ghostty) = self.ghostty.as_ref() else {
            return 0;
        };
        match ghostty.lock().rows() {
            Ok(rows) => rows as usize,
            Err(error) => {
                log::error!("failed to read ghostty row count: {error}");
                0
            }
        }
    }

    /// Returns the number of lines occupied by scrollback plus used screen content.
    pub fn used_lines(&self) -> usize {
        let Some(ghostty) = self.ghostty.as_ref() else {
            return 0;
        };
        match ghostty.lock().used_lines() {
            Ok(lines) => lines,
            Err(error) => {
                log::error!("failed to read ghostty used line count: {error}");
                0
            }
        }
    }

    //To test:
    //- Activate match on terminal (scrolling and selection)
    //- Editor search snapping behavior

    pub fn activate_match(&mut self, index: usize) {
        if let Some(search_match) = self.matches.get(index).cloned() {
            self.set_selection(Some(Selection::simple_range(search_match)));
            if self.vi_mode_enabled {
                self.events
                    .push_back(InternalEvent::MoveViCursorToPoint(search_match.end()));
            } else {
                self.events
                    .push_back(InternalEvent::ScrollToPoint(search_match.start()));
            }
        }
    }

    pub fn select_matches(&mut self, matches: &[Range]) {
        let matches_to_select = self
            .matches
            .iter()
            .filter(|self_match| matches.contains(self_match))
            .cloned()
            .collect::<Vec<_>>();
        for match_to_select in matches_to_select {
            self.set_selection(Some(Selection::simple_range(match_to_select)));
        }
    }

    pub fn select_all(&mut self) {
        // route the range through `SetSelection` to reuse its anchor and clipboard handling.
        let range = self
            .ghostty
            .as_ref()
            .and_then(|ghostty| match ghostty.lock().select_all() {
                Ok(Some(range)) => Some(range.point_range()),
                Ok(None) => None,
                Err(error) => {
                    log::error!("failed to select all in ghostty: {error}");
                    None
                }
            });
        if let Some(range) = range {
            self.set_selection(Some(Selection::simple_range(range)));
        }
    }

    fn set_selection(&mut self, selection: Option<Selection>) {
        self.events
            .push_back(InternalEvent::SetSelection(selection));
    }

    pub fn copy(&mut self, keep_selection: Option<bool>) {
        self.events.push_back(InternalEvent::Copy(keep_selection));
    }

    pub fn clear(&mut self) {
        self.events.push_back(InternalEvent::Clear)
    }

    pub fn scroll_line_up(&mut self) {
        self.events
            .push_back(InternalEvent::Scroll(Scroll::Delta(1)));
    }

    pub fn scroll_up_by(&mut self, lines: usize) {
        self.events
            .push_back(InternalEvent::Scroll(Scroll::Delta(lines as i32)));
    }

    pub fn scroll_line_down(&mut self) {
        self.events
            .push_back(InternalEvent::Scroll(Scroll::Delta(-1)));
    }

    pub fn scroll_down_by(&mut self, lines: usize) {
        self.events
            .push_back(InternalEvent::Scroll(Scroll::Delta(-(lines as i32))));
    }

    pub fn scroll_page_up(&mut self) {
        self.events.push_back(InternalEvent::Scroll(Scroll::PageUp));
    }

    pub fn scroll_page_down(&mut self) {
        self.events
            .push_back(InternalEvent::Scroll(Scroll::PageDown));
    }

    pub fn scroll_to_top(&mut self) {
        self.events.push_back(InternalEvent::Scroll(Scroll::Top));
    }

    pub fn scroll_to_bottom(&mut self) {
        self.events.push_back(InternalEvent::Scroll(Scroll::Bottom));
    }

    /// Scrolls the previous or next shell prompt to the top of the viewport.
    ///
    /// Returns whether the viewport moved.
    pub fn scroll_to_prompt(&mut self, previous: bool, cx: &mut Context<Self>) -> bool {
        let Some(ghostty) = self.ghostty.clone() else {
            return false;
        };
        let scrolled = match ghostty.lock().scroll_to_prompt(previous) {
            Ok(scrolled) => scrolled,
            Err(error) => {
                log::error!("failed to scroll ghostty terminal to a prompt: {error}");
                false
            }
        };
        if scrolled {
            cx.emit(Event::Wakeup);
        }
        scrolled
    }

    pub fn scrolled_to_top(&self) -> bool {
        self.last_content.scrolled_to_top
    }

    pub fn scrolled_to_bottom(&self) -> bool {
        self.last_content.scrolled_to_bottom
    }

    ///Resize the terminal and the PTY.
    pub fn set_size(&mut self, new_bounds: TerminalBounds) {
        let new_bounds = normalize_terminal_bounds(new_bounds);

        let old_bounds = self.last_content.terminal_bounds;
        self.last_content.terminal_bounds = new_bounds;

        // Avoid spamming PTY resizes on pixel-level size changes (e.g. while dragging edges),
        // since those can generate excessive SIGWINCH/reflows and cause visible flicker.
        let requires_resize = old_bounds.num_lines() != new_bounds.num_lines()
            || old_bounds.num_columns() != new_bounds.num_columns()
            || old_bounds.cell_width != new_bounds.cell_width
            || old_bounds.line_height != new_bounds.line_height;

        if !requires_resize {
            return;
        }

        match self.events.back_mut() {
            Some(InternalEvent::Resize(pending_bounds)) => *pending_bounds = new_bounds,
            _ => self.events.push_back(InternalEvent::Resize(new_bounds)),
        }
    }

    /// Write the Input payload to the PTY, if applicable.
    /// (This is a no-op for display-only terminals.)
    fn write_to_pty(&self, input: impl Into<Cow<'static, [u8]>>) {
        let input = input.into();
        #[cfg(any(test, feature = "test-support"))]
        self.pty_write_log.borrow_mut().push(input.to_vec());
        if let TerminalType::Pty {
            resources: PtyResources::Active(pty_tx),
            ..
        } = &self.terminal_type
        {
            if log::log_enabled!(log::Level::Debug) {
                if let Ok(str) = str::from_utf8(&input) {
                    log::debug!("Writing to PTY: {:?}", str);
                } else {
                    log::debug!("Writing to PTY: {:?}", input);
                }
            }
            pty_tx.notify(input);
        }
    }

    pub fn input(&mut self, input: impl Into<Cow<'static, [u8]>>) {
        self.keyboard_input_sent = true;
        self.complete_init_command_startup_handshake();
        self.write_input(input);
    }

    /// Sends a shell-level marker command and returns a task that completes when
    /// the marker appears in terminal output. Already complete for non-PTY
    /// terminals or those whose child has exited.
    ///
    /// Call at most once per terminal: a second handshake drops the previous
    /// `Sender`, which would write the init command twice.
    pub fn start_init_command_startup_handshake(&mut self) -> Task<()> {
        if !self.is_pty() || self.child_exited.is_some() {
            return Task::ready(());
        }

        debug_assert!(
            self.init_command_startup_tx.is_none(),
            "start_init_command_startup_handshake called while a handshake is already in flight"
        );

        let (startup_tx, startup_rx) = async_channel::bounded(1);
        let startup_task = self.background_executor.spawn(async move {
            match startup_rx.recv().await {
                Ok(()) | Err(_) => {}
            }
        });

        let marker_id = NEXT_INIT_COMMAND_STARTUP_MARKER_ID.fetch_add(1, Ordering::Relaxed);
        self.init_command_startup_marker = Some(init_command_startup_marker(marker_id));
        self.init_command_startup_tx = Some(startup_tx);

        let shell_kind = self.template.shell.shell_kind(self.path_style.is_windows());
        let mut input = init_command_startup_marker_command(shell_kind, marker_id).into_bytes();
        input.push(b'\x0d');
        self.write_to_pty(input);

        startup_task
    }

    fn detect_init_command_startup_marker(&mut self) {
        let Some(marker) = self.init_command_startup_marker.as_deref() else {
            return;
        };

        let has_marker = self.ghostty.as_ref().is_some_and(|ghostty| {
            match ghostty
                .lock()
                .last_non_empty_lines(INIT_COMMAND_STARTUP_MARKER_SEARCH_LINES)
            {
                Ok(lines) => lines.iter().any(|line| line.contains(marker)),
                Err(error) => {
                    log::error!("failed to read ghostty terminal lines: {error}");
                    false
                }
            }
        });

        if has_marker {
            self.complete_init_command_startup_handshake();
        }
    }

    fn complete_init_command_startup_handshake(&mut self) {
        self.init_command_startup_marker = None;
        if let Some(startup_tx) = self.init_command_startup_tx.take() {
            match startup_tx.try_send(()) {
                Ok(()) | Err(async_channel::TrySendError::Full(())) => {}
                Err(async_channel::TrySendError::Closed(())) => {}
            }
        }
    }

    /// Write a programmatically-generated command to the PTY as if it had been
    /// typed, without marking the terminal as having received user keyboard
    /// input.
    pub fn write_init_command(&mut self, input: impl Into<Cow<'static, [u8]>>) {
        self.write_input(input);
    }

    pub fn is_pty(&self) -> bool {
        matches!(self.terminal_type, TerminalType::Pty { .. })
    }

    pub fn write_init_command_after_startup(
        &mut self,
        input: impl Into<Cow<'static, [u8]>>,
        cx: &mut Context<Self>,
    ) -> bool {
        // Ends the handshake even if the marker was never seen (timeout
        // fallback), so detection stops scanning on every wakeup.
        self.complete_init_command_startup_handshake();

        if self.keyboard_input_sent || self.child_exited.is_some() {
            return false;
        }

        self.clear_for_init_command(cx);
        self.write_init_command(input);
        true
    }

    fn clear_for_init_command(&mut self, cx: &mut Context<Self>) {
        // clear synchronously so the screen is empty before the init command is written.
        if let Some(ghostty) = self.ghostty.as_ref() {
            let effects = {
                let mut ghostty = ghostty.lock();
                ghostty.clear();
                ghostty.take_effects()
            };
            self.process_ghostty_effects(effects, cx);
        }
        self.reset_cwd_history();
        cx.emit(Event::Wakeup);
    }

    fn write_input(&mut self, input: impl Into<Cow<'static, [u8]>>) {
        let input = input.into();
        if !self.is_remote_terminal && input.contains(&b'\r') {
            // record the command position before the echo scrolls, so a later cwd change is
            // attributed to it.
            let history_size = self.total_lines().saturating_sub(self.viewport_lines());
            self.pending_cwd_boundary = Some(Self::scrollback_position(
                self.last_content.cursor.point.line,
                history_size,
            ));
        }

        self.events.push_back(InternalEvent::Scroll(Scroll::Bottom));
        self.events.push_back(InternalEvent::SetSelection(None));

        #[cfg(any(test, feature = "test-support"))]
        self.input_log.push(input.to_vec());

        self.write_to_pty(input);
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn take_input_log(&mut self) -> Vec<Vec<u8>> {
        std::mem::take(&mut self.input_log)
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn take_pty_write_log(&mut self) -> Vec<Vec<u8>> {
        std::mem::take(self.pty_write_log.get_mut())
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn keyboard_input_sent(&self) -> bool {
        self.keyboard_input_sent
    }

    pub fn toggle_vi_mode(&mut self) {
        self.events.push_back(InternalEvent::ToggleViMode);
    }

    pub fn vi_motion(&mut self, keystroke: &Keystroke) {
        if !self.vi_mode_enabled {
            return;
        }

        let key: Cow<'_, str> = if keystroke.modifiers.shift {
            Cow::Owned(keystroke.key.to_uppercase())
        } else {
            Cow::Borrowed(keystroke.key.as_str())
        };

        let motion: Option<ViMotion> = match key.as_ref() {
            "h" | "left" => Some(ViMotion::Left),
            "j" | "down" => Some(ViMotion::Down),
            "k" | "up" => Some(ViMotion::Up),
            "l" | "right" => Some(ViMotion::Right),
            "w" => Some(ViMotion::WordRight),
            "b" if !keystroke.modifiers.control => Some(ViMotion::WordLeft),
            "e" => Some(ViMotion::WordRightEnd),
            "%" => Some(ViMotion::Bracket),
            "$" => Some(ViMotion::Last),
            "0" => Some(ViMotion::First),
            "^" => Some(ViMotion::FirstOccupied),
            "H" => Some(ViMotion::High),
            "M" => Some(ViMotion::Middle),
            "L" => Some(ViMotion::Low),
            "{" => Some(ViMotion::ParagraphUp),
            "}" => Some(ViMotion::ParagraphDown),
            _ => None,
        };

        if let Some(motion) = motion {
            let cursor = self.last_content.cursor.point;
            let cursor_pos = GpuiPoint {
                x: cursor.column as f32 * self.last_content.terminal_bounds.cell_width,
                y: cursor.line as f32 * self.last_content.terminal_bounds.line_height,
            };
            self.events
                .push_back(InternalEvent::UpdateSelection(cursor_pos));
            self.events.push_back(InternalEvent::ViMotion(motion));
            return;
        }

        let scroll_motion = match key.as_ref() {
            "g" => Some(Scroll::Top),
            "G" => Some(Scroll::Bottom),
            "b" if keystroke.modifiers.control => Some(Scroll::PageUp),
            "f" if keystroke.modifiers.control => Some(Scroll::PageDown),
            "d" if keystroke.modifiers.control => {
                let amount = self.last_content.terminal_bounds.line_height().to_f64() as i32 / 2;
                Some(Scroll::Delta(-amount))
            }
            "u" if keystroke.modifiers.control => {
                let amount = self.last_content.terminal_bounds.line_height().to_f64() as i32 / 2;
                Some(Scroll::Delta(amount))
            }
            _ => None,
        };

        if let Some(scroll_motion) = scroll_motion {
            self.events.push_back(InternalEvent::Scroll(scroll_motion));
            return;
        }

        match key.as_ref() {
            "v" => {
                let point = self.last_content.cursor.point;
                let selection_type = SelectionType::Simple;
                let selection = Selection::new(selection_type, point);
                self.events
                    .push_back(InternalEvent::SetSelection(Some(selection)));
            }

            "V" => {
                let point = self.last_content.cursor.point;
                let selection_type = SelectionType::Lines;
                let selection = Selection::new(selection_type, point);
                self.events
                    .push_back(InternalEvent::SetSelection(Some(selection)));
            }

            "escape" => {
                self.events.push_back(InternalEvent::SetSelection(None));
            }

            "y" => {
                self.copy(Some(false));
            }

            "i" => {
                self.scroll_to_bottom();
                self.toggle_vi_mode();
            }
            _ => {}
        }
    }

    pub fn try_keystroke(&mut self, keystroke: &Keystroke, option_as_meta: bool) -> bool {
        self.try_key_down(keystroke, option_as_meta, false)
    }

    /// Like `try_keystroke`, but reports a held key as a repeat to programs that requested event
    /// types through the Kitty keyboard protocol.
    pub fn try_key_down(
        &mut self,
        keystroke: &Keystroke,
        option_as_meta: bool,
        is_held: bool,
    ) -> bool {
        if self.vi_mode_enabled {
            self.vi_motion(keystroke);
            return true;
        }

        let kitty_encoding = self.ghostty.as_ref().and_then(|ghostty| {
            ghostty
                .lock()
                .encode_kitty_key(
                    keystroke,
                    option_as_meta,
                    if is_held {
                        libghostty_vt::key::Action::Repeat
                    } else {
                        libghostty_vt::key::Action::Press
                    },
                )
                .log_err()
                .flatten()
        });
        if let Some(encoded) = kitty_encoding {
            self.input(encoded);
            return true;
        }

        let esc = to_esc_str(keystroke, self.last_content.mode, option_as_meta);
        if let Some(esc) = esc {
            match esc {
                Cow::Borrowed(string) => self.input(string.as_bytes()),
                Cow::Owned(string) => self.input(string.into_bytes()),
            };
            true
        } else {
            false
        }
    }

    /// Reports a key release to programs that requested release events through the Kitty
    /// keyboard protocol.
    pub fn try_key_release(&mut self, keystroke: &Keystroke, option_as_meta: bool) -> bool {
        if self.vi_mode_enabled {
            return false;
        }
        let encoded = self.ghostty.as_ref().and_then(|ghostty| {
            ghostty
                .lock()
                .encode_kitty_key(
                    keystroke,
                    option_as_meta,
                    libghostty_vt::key::Action::Release,
                )
                .log_err()
                .flatten()
        });
        let Some(encoded) = encoded else {
            return false;
        };
        self.input(encoded);
        true
    }

    pub fn try_modifiers_change(
        &mut self,
        modifiers: &Modifiers,
        mode: MouseInputMode,
        window: &Window,
        cx: &mut Context<Self>,
    ) {
        self.schedule_find_hyperlink(*modifiers, window.mouse_position(), mode, cx);
    }

    ///Paste text into the terminal
    pub fn paste(&mut self, text: &str) {
        let paste_text = if self.last_content.mode.contains(Modes::BRACKETED_PASTE) {
            format!("{}{}{}", "\x1b[200~", text.replace('\x1b', ""), "\x1b[201~")
        } else {
            text.replace("\r\n", "\r").replace('\n', "\r")
        };

        self.input(paste_text.into_bytes());
    }

    pub fn sync(&mut self, mode: MouseInputMode, window: &mut Window, cx: &mut Context<Self>) {
        //Note that the ordering of events matters for event processing
        while let Some(e) = self.events.pop_front() {
            self.process_terminal_event(&e, mode, window, cx)
        }
        self.refresh_last_content_from_ghostty(cx);
        if self.last_content.grid_lines_change == GridLinesChange::Changed {
            debug_assert!(self.last_content.last_hovered_word.is_none());
            self.refresh_hovered_word(mode, window, cx);

            // Because refresh_hovered_word() may result
            // in new events, but will not trigger a repaint
            if !self.events.is_empty() {
                cx.emit(Event::Wakeup);
            }
        }
    }

    /// Rebuilds `last_content` from Ghostty without needing a `Window`.
    fn refresh_last_content_from_ghostty(&mut self, cx: &mut Context<Self>) {
        // no Ghostty backend exists after a failed display-only construction.
        let Some(ghostty) = self.ghostty.clone() else {
            return;
        };

        let mut content = Content {
            terminal_bounds: self.last_content.terminal_bounds,
            images: self.last_content.images.clone(),
            ..Default::default()
        };
        content.columns = content.terminal_bounds.num_columns();

        // hold the lock for the whole function so all fields come from one consistent state.
        let mut ghostty = ghostty.lock();

        // keep showing the previous frame while a program redraws inside a synchronized update,
        // so full-screen programs never show half-drawn frames.
        match ghostty.synchronized_output_deferral() {
            Ok(ghostty::SynchronizedOutputDeferral::Render) => {}
            Ok(ghostty::SynchronizedOutputDeferral::Defer) => return,
            Ok(ghostty::SynchronizedOutputDeferral::DeferStarted(generation)) => {
                let ghostty_handle = self.ghostty.clone();
                cx.spawn(async move |this, cx| {
                    cx.background_executor()
                        .timer(ghostty::SYNCHRONIZED_OUTPUT_TIMEOUT)
                        .await;
                    if let Some(ghostty_handle) = ghostty_handle {
                        ghostty_handle.lock().expire_synchronized_output(generation);
                    }
                    this.update(cx, |_, cx| cx.emit(Event::Wakeup)).ok();
                })
                .detach();
                return;
            }
            Err(error) => {
                log::error!("failed to read ghostty synchronized output mode: {error}");
            }
        }

        match ghostty.build_content() {
            Ok((cells, mode, display_offset)) => {
                content.cells = cells;
                content.mode = mode;
                content.display_offset = display_offset;
            }
            Err(error) => {
                log::error!("failed to build ghostty terminal content: {error}");
            }
        }
        let vi_cursor = ghostty.vi_cursor();
        match ghostty.content_metadata(content.display_offset, vi_cursor) {
            Ok(metadata) => {
                content.cursor = metadata.cursor;
                content.cursor_char = metadata.cursor_char;
                content.scrolled_to_top = metadata.scrolled_to_top;
                content.scrolled_to_bottom = metadata.scrolled_to_bottom;
                // the only consumer assigns the value unconditionally.
                cx.emit(Event::BlinkChanged(metadata.cursor_blinking));
            }
            Err(error) => {
                log::error!("failed to render ghostty terminal metadata: {error}");
            }
        }
        match ghostty.image_placements() {
            Ok(images) => content.images = images,
            Err(error) => {
                log::error!("failed to read ghostty image placements: {error}");
            }
        }
        match ghostty.live_image_ids() {
            Ok(ids) => content.live_image_ids = ids,
            Err(error) => {
                log::error!("failed to read ghostty image ids: {error}");
            }
        }
        content.selection = ghostty.selection_range();

        match ghostty.rows() {
            Ok(screen_lines) => content.screen_lines = screen_lines as usize,
            Err(error) => {
                log::error!("failed to read ghostty row count: {error}");
            }
        }
        match ghostty.total_lines() {
            Ok(total_lines) => content.total_lines = total_lines,
            Err(error) => {
                log::error!("failed to read ghostty total line count: {error}");
            }
        }
        drop(ghostty);

        // whether the bottom row holds the cursor or any content.
        let bottom_line = content.screen_lines as i32 - 1 - content.display_offset as i32;
        content.bottom_row_occupied = content.cursor.point.line >= bottom_line
            || content
                .cells
                .iter()
                .rev()
                .take_while(|cell| cell.point.line >= bottom_line)
                .any(|cell| cell.cell.character() != ' ');

        // carry the hovered word forward only while the grid shape is unchanged.
        let (last_hovered_word, grid_lines_change) =
            adjusted_last_hovered_word(&content, &self.last_content);
        content.last_hovered_word = last_hovered_word;
        content.grid_lines_change = grid_lines_change;

        self.last_content = content;
    }

    /// Calls `f` with the cells of the most recently synced content.
    pub fn with_renderable_cells<R>(
        &self,
        f: impl FnOnce(std::slice::Iter<'_, IndexedCell>) -> R,
    ) -> R {
        f(self.last_content.cells.iter())
    }

    pub fn get_content(&self) -> String {
        let Some(ghostty) = self.ghostty.as_ref() else {
            return String::new();
        };
        match ghostty.lock().buffer_text() {
            Ok(text) => text,
            Err(error) => {
                log::error!("failed to read ghostty terminal content: {error}");
                String::new()
            }
        }
    }

    pub fn focus_in(&self) {
        if self.last_content.mode.contains(Modes::FOCUS_IN_OUT) {
            self.write_to_pty("\x1b[I".as_bytes());
        }
    }

    pub fn focus_out(&mut self) {
        if self.last_content.mode.contains(Modes::FOCUS_IN_OUT) {
            self.write_to_pty("\x1b[O".as_bytes());
        }
    }

    fn mouse_changed(&mut self, point: Point, side: SelectionSide) -> bool {
        match self.last_mouse {
            Some((old_point, old_side)) => {
                if old_point == point && old_side == side {
                    false
                } else {
                    self.last_mouse = Some((point, side));
                    true
                }
            }
            None => {
                self.last_mouse = Some((point, side));
                true
            }
        }
    }

    pub fn mouse_mode(&self, shift: bool, mode: MouseInputMode) -> bool {
        mode == MouseInputMode::ReportToTerminal
            && self.last_content.mode.intersects(Modes::MOUSE_MODE)
            && !shift
    }

    fn can_open_links(&self, shift: bool, mode: MouseInputMode, cx: &App) -> bool {
        TerminalSettings::get_global(cx).open_links_in_mouse_mode || !self.mouse_mode(shift, mode)
    }

    pub fn mouse_move(&mut self, e: &MouseMoveEvent, mode: MouseInputMode, cx: &mut Context<Self>) {
        let position = e.position - self.last_content.terminal_bounds.bounds.origin;
        if self.mouse_mode(e.modifiers.shift, mode) {
            // A ctrl/cmd press on a link suppressed its button-press report in
            // `mouse_down`. Since the app never saw the press, we must swallow
            // the whole gesture rather than forward later motion/release
            // reports, which would be a press-less (malformed) sequence.
            // `mouse_up` resolves it: release on the same link opens it,
            // otherwise the gesture is dropped.
            if self.mouse_down_hyperlink.is_none() {
                let (point, side) = grid_point_and_side(
                    position,
                    self.last_content.terminal_bounds,
                    self.last_content.display_offset,
                );

                if self.mouse_changed(point, side) {
                    let bytes = mouse_moved_report(
                        point,
                        e.pressed_button,
                        e.modifiers,
                        self.last_content.mode,
                    );

                    if let Some(bytes) = bytes {
                        self.write_to_pty(bytes);
                    }
                }
            }
            // A drag that did not start on a link belongs to the app, so
            // releasing over a link will not open it.
            if e.pressed_button.is_some()
                && !self.mouse_down_hyperlink.as_ref().is_some_and(|hyperlink| {
                    hyperlink.range.contains(grid_point(
                        position,
                        self.last_content.terminal_bounds,
                        self.last_content.display_offset,
                    ))
                })
            {
                self.clear_hyperlink(cx);
                cx.notify();
                return;
            }
        }
        self.schedule_find_hyperlink(e.modifiers, e.position, mode, cx);
        cx.notify();
    }

    fn schedule_find_hyperlink(
        &mut self,
        modifiers: Modifiers,
        position: GpuiPoint<Pixels>,
        mode: MouseInputMode,
        cx: &mut Context<Self>,
    ) {
        if self.selection_phase == SelectionPhase::Selecting
            || !modifiers.secondary(cx)
            || !self.last_content.terminal_bounds.bounds.contains(&position)
            || !self.can_open_links(modifiers.shift, mode, cx)
        {
            self.clear_hyperlink(cx);
            return;
        }

        // Throttle hyperlink searches to avoid excessive processing
        let now = Instant::now();
        let throttle = !self
            .last_hyperlink_search_position
            .map_or(true, |last_pos| {
                // Only search if mouse moved significantly or enough time passed
                let distance_moved = ((position.x - last_pos.x).abs()
                    + (position.y - last_pos.y).abs())
                    > FIND_HYPERLINK_THROTTLE_PX;
                let time_elapsed =
                    now.duration_since(self.last_mouse_move_time) > FIND_HYPERLINK_THROTTLE;
                distance_moved || time_elapsed
            });

        #[cfg(test)]
        let throttle = if self.suppress_hyperlink_throttle_once {
            self.suppress_hyperlink_throttle_once = false;
            false
        } else {
            throttle
        };

        if throttle {
            return;
        }

        self.last_mouse_move_time = now;
        self.last_hyperlink_search_position = Some(position);
        self.events.push_back(InternalEvent::FindHyperlink(
            position - self.last_content.terminal_bounds.bounds.origin,
            false,
        ));
        cx.notify();
    }

    pub fn select_word_at_event_position(&mut self, e: &MouseDownEvent) {
        let position = e.position - self.last_content.terminal_bounds.bounds.origin;
        let point = grid_point(
            position,
            self.last_content.terminal_bounds,
            self.last_content.display_offset,
        );
        let selection = Selection::new(SelectionType::Semantic, point);
        self.events
            .push_back(InternalEvent::SetSelection(Some(selection)));
    }

    pub fn mouse_drag(
        &mut self,
        e: &MouseMoveEvent,
        region: Bounds<Pixels>,
        mode: MouseInputMode,
        cx: &mut Context<Self>,
    ) {
        let position = e.position - self.last_content.terminal_bounds.bounds.origin;
        if !self.mouse_mode(e.modifiers.shift, mode) {
            if let Some(hyperlink) = &self.mouse_down_hyperlink {
                let point = grid_point(
                    position,
                    self.last_content.terminal_bounds,
                    self.last_content.display_offset,
                );

                if !hyperlink.range.contains(point) {
                    self.mouse_down_hyperlink = None;
                } else {
                    return;
                }
            }

            // Ignore tiny pointer movements so that a click that jitters by a
            // pixel or two (e.g. the window-focusing click) does not begin a
            // selection. Mirrors the drag threshold used by gpui's `div`.
            if self.selection_phase != SelectionPhase::Selecting
                && let Some(mouse_down_position) = self.mouse_down_position
                && (e.position - mouse_down_position).magnitude() <= SELECTION_DRAG_THRESHOLD
            {
                return;
            }

            self.selection_phase = SelectionPhase::Selecting;
            // Alacritty has the same ordering, of first updating the selection
            // then scrolling 15ms later
            self.events
                .push_back(InternalEvent::UpdateSelection(position));

            // Doesn't make sense to scroll the alt screen
            if !self.last_content.mode.contains(Modes::ALT_SCREEN) {
                let scroll_lines = match self.drag_line_delta(e, region) {
                    Some(value) => value,
                    None => return,
                };

                self.events
                    .push_back(InternalEvent::Scroll(Scroll::Delta(scroll_lines)));
            }

            cx.notify();
        }
    }

    fn drag_line_delta(&self, e: &MouseMoveEvent, region: Bounds<Pixels>) -> Option<i32> {
        let top = region.origin.y;
        let bottom = region.bottom_left().y;

        let scroll_lines = if e.position.y < top {
            let scroll_delta = (top - e.position.y).pow(1.1);
            (scroll_delta / self.last_content.terminal_bounds.line_height).ceil() as i32
        } else if e.position.y > bottom {
            let scroll_delta = -((e.position.y - bottom).pow(1.1));
            (scroll_delta / self.last_content.terminal_bounds.line_height).floor() as i32
        } else {
            return None;
        };

        Some(scroll_lines.clamp(-3, 3))
    }

    pub fn mouse_down(&mut self, e: &MouseDownEvent, mode: MouseInputMode, cx: &mut Context<Self>) {
        let position = e.position - self.last_content.terminal_bounds.bounds.origin;
        let point = grid_point(
            position,
            self.last_content.terminal_bounds,
            self.last_content.display_offset,
        );

        if e.button == MouseButton::Left
            && e.modifiers.secondary(cx)
            && self.can_open_links(e.modifiers.shift, mode, cx)
        {
            self.mouse_down_hyperlink = self.find_hyperlink_at_point(point);

            if self.mouse_down_hyperlink.is_some() {
                return;
            }
        }

        if self.mouse_mode(e.modifiers.shift, mode) {
            let bytes =
                mouse_button_report(point, e.button, e.modifiers, true, self.last_content.mode);

            if let Some(bytes) = bytes {
                self.write_to_pty(bytes);
            }
        } else {
            match e.button {
                MouseButton::Left => {
                    self.mouse_down_position = Some(e.position);
                    let point = grid_point(
                        position,
                        self.last_content.terminal_bounds,
                        self.last_content.display_offset,
                    );

                    let selection_type = match e.click_count {
                        0 => return, //This is a release
                        1 => Some(SelectionType::Simple),
                        2 => Some(SelectionType::Semantic),
                        3 => Some(SelectionType::Lines),
                        _ => None,
                    };

                    if selection_type == Some(SelectionType::Simple) && e.modifiers.shift {
                        if self.last_content.selection.is_some() {
                            // Shift+click extends the existing selection to this point.
                            self.events
                                .push_back(InternalEvent::UpdateSelection(position));
                        } else {
                            // With no selection yet, Shift is the escape hatch for
                            // selecting text while an app has mouse tracking enabled,
                            // so anchor a selection here for the drag to extend.
                            self.events.push_back(InternalEvent::SetSelection(Some(
                                Selection::new(SelectionType::Simple, point),
                            )));
                        }
                        return;
                    }

                    let selection =
                        selection_type.map(|selection_type| Selection::new(selection_type, point));

                    if let Some(selection) = selection {
                        self.events
                            .push_back(InternalEvent::SetSelection(Some(selection)));
                    }
                }
                #[cfg(any(target_os = "linux", target_os = "freebsd"))]
                MouseButton::Middle => {
                    if mode == MouseInputMode::ReportToTerminal
                        && let Some(item) = cx.read_from_primary()
                    {
                        let text = item.text().unwrap_or_default();
                        self.paste(&text);
                    }
                }
                _ => {}
            }
        }
    }

    pub fn mouse_up(&mut self, e: &MouseUpEvent, mode: MouseInputMode, cx: &Context<Self>) {
        let setting = TerminalSettings::get_global(cx);

        let position = e.position - self.last_content.terminal_bounds.bounds.origin;
        if let Some(mouse_down_hyperlink) = self.mouse_down_hyperlink.take() {
            let point = grid_point(
                position,
                self.last_content.terminal_bounds,
                self.last_content.display_offset,
            );

            if self
                .find_hyperlink_at_point(point)
                .is_some_and(|mouse_up_hyperlink| mouse_up_hyperlink == mouse_down_hyperlink)
            {
                self.events
                    .push_back(InternalEvent::ProcessHyperlink(mouse_down_hyperlink, true));
                self.selection_phase = SelectionPhase::Ended;
                self.last_mouse = None;
                self.mouse_down_position = None;
                return;
            }

            if self.mouse_mode(e.modifiers.shift, mode) {
                self.selection_phase = SelectionPhase::Ended;
                self.last_mouse = None;
                self.mouse_down_position = None;
                return;
            }
        }

        if self.mouse_mode(e.modifiers.shift, mode) {
            let point = grid_point(
                position,
                self.last_content.terminal_bounds,
                self.last_content.display_offset,
            );

            let bytes =
                mouse_button_report(point, e.button, e.modifiers, false, self.last_content.mode);

            if let Some(bytes) = bytes {
                self.write_to_pty(bytes);
            }
        } else {
            if e.button == MouseButton::Left && setting.copy_on_select {
                self.copy(Some(true));
            }

            //Hyperlinks
            if self.selection_phase == SelectionPhase::Ended {
                let mouse_cell_index =
                    content_index_for_mouse(position, &self.last_content.terminal_bounds);
                if let Some(link) = self
                    .last_content
                    .cells
                    .get(mouse_cell_index)
                    .and_then(|cell| cell.hyperlink())
                {
                    cx.open_url(link.uri());
                } else if e.modifiers.secondary(cx) {
                    self.events
                        .push_back(InternalEvent::FindHyperlink(position, true));
                }
            }
        }

        self.selection_phase = SelectionPhase::Ended;
        self.last_mouse = None;
        self.mouse_down_position = None;
    }

    ///Scroll the terminal
    pub fn scroll_wheel(&mut self, e: &ScrollEvent, scroll_multiplier: f32, mode: MouseInputMode) {
        let mouse_mode = self.mouse_mode(e.shift, mode);
        let scroll_multiplier = if mouse_mode { 1. } else { scroll_multiplier };

        if let Some(scroll_lines) = self.determine_scroll_lines(e, scroll_multiplier)
            && scroll_lines != 0
        {
            if mouse_mode {
                let point = grid_point(
                    e.position - self.last_content.terminal_bounds.bounds.origin,
                    self.last_content.terminal_bounds,
                    self.last_content.display_offset,
                );

                if let Some(scrolls) = scroll_report(point, scroll_lines, e, self.last_content.mode)
                {
                    for scroll in scrolls {
                        self.write_to_pty(scroll);
                    }
                };
            } else if mode == MouseInputMode::ReportToTerminal
                && self
                    .last_content
                    .mode
                    .contains(Modes::ALT_SCREEN | Modes::ALTERNATE_SCROLL)
                && !e.shift
            {
                self.write_to_pty(alt_scroll(scroll_lines));
            } else {
                self.events
                    .push_back(InternalEvent::Scroll(Scroll::Delta(scroll_lines)));
            }
        }
    }

    fn refresh_hovered_word(
        &mut self,
        mode: MouseInputMode,
        window: &Window,
        cx: &mut Context<Self>,
    ) {
        self.schedule_find_hyperlink(window.modifiers(), window.mouse_position(), mode, cx);
    }

    fn determine_scroll_lines(&mut self, e: &ScrollEvent, scroll_multiplier: f32) -> Option<i32> {
        let line_height = self.last_content.terminal_bounds.line_height;
        match e.touch_phase {
            /* Reset scroll state on started */
            TouchPhase::Started => {
                self.scroll_px = px(0.);
                None
            }
            /* Calculate the appropriate scroll lines */
            TouchPhase::Moved => {
                let old_offset = (self.scroll_px / line_height) as i32;

                self.scroll_px += e.delta.pixel_delta(line_height).y * scroll_multiplier;

                let new_offset = (self.scroll_px / line_height) as i32;

                // Whenever we hit the edges, reset our stored scroll to 0
                // so we can respond to changes in direction quickly
                self.scroll_px %= self.last_content.terminal_bounds.height();

                Some(new_offset - old_offset)
            }
            // Cancellation does not commit a scroll, same as a plain end.
            TouchPhase::Ended | TouchPhase::Cancelled => None,
        }
    }

    pub fn find_matches(&self, searcher: Search, cx: &Context<Self>) -> Task<Vec<Range>> {
        let Some(ghostty) = self.ghostty.clone() else {
            return Task::ready(Vec::new());
        };
        cx.background_spawn(async move {
            match ghostty.lock().search_matches(&searcher.ghostty_search) {
                Ok(matches) => matches,
                Err(error) => {
                    log::error!("failed to search ghostty terminal: {error}");
                    Vec::new()
                }
            }
        })
    }

    pub fn working_directory(&self) -> Option<PathBuf> {
        if self.is_remote_terminal {
            // We can't yet reliably detect the working directory of a shell on the
            // SSH host. Until we can do that, it doesn't make sense to display
            // the working directory on the client and persist that.
            None
        } else {
            self.client_side_working_directory()
        }
    }

    /// Records a working directory change at the position stashed by `write_input`.
    ///
    /// Uses the cursor position if nothing was stashed.
    pub(crate) fn record_cwd_change(&mut self, new_working_directory: PathBuf) {
        if self.is_remote_terminal {
            return;
        }

        let scrollback_position = self.pending_cwd_boundary.take().unwrap_or_else(|| {
            let history_size = self.total_lines().saturating_sub(self.viewport_lines());
            Self::scrollback_position(self.last_content.cursor.point.line, history_size)
        });
        self.cwd_history.push(CwdHistoryEntry {
            scrollback_position,
            working_directory: new_working_directory,
        });
    }

    /// Discards `cwd_history` after a clear or reflow invalidated its positions.
    fn reset_cwd_history(&mut self) {
        self.pending_cwd_boundary = None;
        self.cwd_history = self
            .working_directory()
            .map(|working_directory| {
                vec![CwdHistoryEntry {
                    scrollback_position: i32::MIN,
                    working_directory,
                }]
            })
            .unwrap_or_default();
    }

    /// Returns the working directory current when `line` was produced.
    ///
    /// Falls back to the current working directory.
    fn cwd_at_line(&self, line: i32, history_size: usize) -> Option<PathBuf> {
        // Once the scrollback cap is reached, evictions move retained lines without changing
        // `history_size`, so stored row offsets no longer identify their original lines.
        if self.is_remote_terminal
            || self.cwd_history.is_empty()
            || history_size >= self.scrolling_history
        {
            return self.working_directory();
        }
        let scrollback_position = Self::scrollback_position(line, history_size);
        self.cwd_history
            .iter()
            .rev()
            .find(|entry| entry.scrollback_position <= scrollback_position)
            .map(|entry| entry.working_directory.clone())
            .or_else(|| self.working_directory())
    }

    fn scrollback_position(line: i32, history_size: usize) -> i32 {
        let history_size = i32::try_from(history_size).unwrap_or(i32::MAX);
        history_size.saturating_add(line)
    }

    /// Normalizes the command name of the foreground process, if one is known.
    pub fn foreground_process_command_name(&self) -> Option<String> {
        match &self.terminal_type {
            TerminalType::Pty { info, .. } => info
                .current
                .read()
                .as_ref()
                .and_then(|process| foreground_process_command_from_argv(&process.argv)),
            TerminalType::DisplayOnly => None,
        }
    }

    /// Returns the working directory of the process that's connected to the PTY.
    /// That means it returns the working directory of the local shell or program
    /// that's running inside the terminal.
    ///
    /// This does *not* return the working directory of the shell that runs on the
    /// remote host, in case Zed is connected to a remote host.
    fn client_side_working_directory(&self) -> Option<PathBuf> {
        match &self.terminal_type {
            TerminalType::Pty { info, .. } => info
                .current
                .read()
                .as_ref()
                .map(|process| process.cwd.clone()),
            TerminalType::DisplayOnly => None,
        }
    }

    pub fn title(&self, truncate: bool) -> String {
        const MAX_CHARS: usize = 25;
        match &self.task {
            Some(task_state) => {
                if truncate {
                    truncate_and_trailoff(&task_state.spawned_task.label, MAX_CHARS)
                } else {
                    task_state.spawned_task.full_label.clone()
                }
            }
            None => self
                .title_override
                .as_ref()
                .map(|title_override| title_override.to_string())
                .unwrap_or_else(|| match &self.terminal_type {
                    TerminalType::Pty { info, .. } => info
                        .current
                        .read()
                        .as_ref()
                        .map(|fpi| {
                            let process_file = fpi
                                .cwd
                                .file_name()
                                .map(|name| name.to_string_lossy().into_owned())
                                .unwrap_or_default();

                            let argv = fpi.argv.as_slice();
                            let process_name = format!(
                                "{}{}",
                                fpi.name,
                                if !argv.is_empty() {
                                    format!(" {}", (argv[1..]).join(" "))
                                } else {
                                    "".to_string()
                                }
                            );
                            let (process_file, process_name) = if truncate {
                                (
                                    truncate_and_trailoff(&process_file, MAX_CHARS),
                                    truncate_and_trailoff(&process_name, MAX_CHARS),
                                )
                            } else {
                                (process_file, process_name)
                            };
                            format!("{process_file} — {process_name}")
                        })
                        .unwrap_or_else(|| "Terminal".to_string()),
                    TerminalType::DisplayOnly => "Terminal".to_string(),
                }),
        }
    }

    pub fn kill_active_task(&mut self) {
        if let Some(task) = self.task()
            && task.status == TaskStatus::Running
        {
            match &self.terminal_type {
                TerminalType::Pty { info, .. } => {
                    // First kill the foreground process group (the command running in the shell)
                    info.kill_current_process();
                    // Then kill the shell itself so that the terminal exits properly
                    // and wait_for_completed_task can complete
                    info.kill_child_process();
                }
                TerminalType::DisplayOnly => {
                    // Non-PTY task terminals own their subprocess directly.
                    if let Some(subprocess) = &self.subprocess {
                        subprocess.kill();
                    }
                }
            }
        }
    }

    /// Returns whether this terminal still owns its live PTY sender.
    pub fn has_active_pty_resources(&self) -> bool {
        matches!(
            self.terminal_type,
            TerminalType::Pty {
                resources: PtyResources::Active(_),
                ..
            }
        )
    }

    /// Releases live PTY resources while retaining process metadata and buffered output.
    ///
    /// Calling this method after the resources have already been released is a no-op.
    pub fn release_pty_resources(&mut self) {
        let TerminalType::Pty { resources, info } = &mut self.terminal_type else {
            return;
        };
        let PtyResources::Active(pty_tx) = std::mem::replace(resources, PtyResources::Released)
        else {
            return;
        };
        let info = info.clone();

        pty_tx.shutdown();
        info.terminate_child_process();

        let timer = self.background_executor.timer(Duration::from_millis(100));
        self.background_executor
            .spawn(async move {
                timer.await;
                info.kill_child_process();
            })
            .detach();
    }

    pub fn pid(&self) -> Option<sysinfo::Pid> {
        match &self.terminal_type {
            TerminalType::Pty { info, .. } => info.pid(),
            TerminalType::DisplayOnly => None,
        }
    }

    pub fn pid_getter(&self) -> Option<&ProcessIdGetter> {
        match &self.terminal_type {
            TerminalType::Pty { info, .. } => Some(info.pid_getter()),
            TerminalType::DisplayOnly => None,
        }
    }

    pub fn task(&self) -> Option<&TaskState> {
        self.task.as_ref()
    }

    pub fn hold_until_exit(&mut self, guard: Box<dyn Any + Send>) {
        if self.child_exited.is_none() {
            self.exit_guard = Some(guard);
        }
    }

    pub fn wait_for_completed_task(&self, cx: &App) -> Task<Option<ExitStatus>> {
        if let Some(task) = self.task() {
            if task.status == TaskStatus::Running {
                let completion_receiver = task.completion_rx.clone();
                return cx.spawn(async move |_| completion_receiver.recv().await.ok().flatten());
            } else if let Ok(status) = task.completion_rx.try_recv() {
                return Task::ready(status);
            }
        }
        Task::ready(None)
    }

    fn register_task_finished(
        &mut self,
        exit_status: Option<ExitStatus>,
        cx: &mut Context<Terminal>,
    ) {
        self.set_progress(None, cx);
        self.exit_guard.take();
        if let Some(tx) = &self.completion_tx {
            tx.try_send(exit_status).ok();
        }
        if let Some(e) = exit_status {
            self.child_exited = Some(e);
        }
        self.complete_init_command_startup_handshake();
        let task = match &mut self.task {
            Some(task) => task,
            None => {
                // For interactive shells (no task), we need to differentiate:
                // 1. User-initiated exits (typed "exit", Ctrl+D, etc.): always close,
                //    even if the shell exits with a non-zero code (e.g. after `false`).
                // 2. Shell spawn failures (bad $SHELL): don't close, so the user sees
                //    the error. Spawn failures never receive keyboard input.
                let should_close = if self.keyboard_input_sent {
                    true
                } else {
                    self.child_exited.is_none_or(|e| e.code() == Some(0))
                };
                if should_close {
                    cx.emit(Event::CloseTerminal);
                }
                return;
            }
        };
        if task.status != TaskStatus::Running {
            return;
        }
        match exit_status.and_then(|e| e.code()) {
            Some(error_code) => {
                task.status.register_task_exit(error_code);
            }
            None => {
                task.status.register_terminal_exit();
            }
        };

        let (finished_successfully, task_line, command_line) = task_summary(task, exit_status);
        let mut lines_to_show = Vec::new();
        if task.spawned_task.show_summary {
            lines_to_show.push(task_line.as_str());
        }
        if task.spawned_task.show_command {
            lines_to_show.push(command_line.as_str());
        }
        let hide = task.spawned_task.hide;

        if !lines_to_show.is_empty()
            && let Some(ghostty) = self.ghostty.as_ref()
        {
            // a leading `\r\n` starts a fresh line.
            let mut text = String::from("\r\n");
            for line in &lines_to_show {
                text.push_str(line);
                text.push_str("\r\n");
            }
            let effects = {
                let mut ghostty = ghostty.lock();
                ghostty.write(text.as_bytes());
                ghostty.take_effects()
            };
            self.process_ghostty_effects(effects, cx);
        }

        match hide {
            HideStrategy::Never => {}
            HideStrategy::Always => {
                cx.emit(Event::CloseTerminal);
            }
            HideStrategy::OnSuccess => {
                if finished_successfully {
                    cx.emit(Event::CloseTerminal);
                }
            }
        }
    }

    pub fn vi_mode_enabled(&self) -> bool {
        self.vi_mode_enabled
    }

    pub fn clone_builder(&self, cx: &App, cwd: Option<PathBuf>) -> Task<Result<TerminalBuilder>> {
        let working_directory = self.working_directory().or_else(|| cwd);
        self.clone_template().build(
            working_directory,
            self.template.shell.clone(),
            self.template.env.clone(),
            cx,
        )
    }

    pub fn clone_template(&self) -> TerminalCloneTemplate {
        TerminalCloneTemplate {
            cursor_shape: self.template.cursor_shape,
            alternate_scroll: self.template.alternate_scroll,
            max_scroll_history_lines: self.template.max_scroll_history_lines,
            path_hyperlink_regexes: self.template.path_hyperlink_regexes.clone(),
            path_hyperlink_timeout: self.template.path_hyperlink_timeout,
            is_remote_terminal: self.is_remote_terminal,
            window_id: self.template.window_id,
            activation_script: self.activation_script.clone(),
            path_style: self.path_style,
        }
    }
}

pub struct TerminalCloneTemplate {
    cursor_shape: SettingsCursorShape,
    alternate_scroll: AlternateScroll,
    max_scroll_history_lines: Option<usize>,
    path_hyperlink_regexes: Vec<String>,
    path_hyperlink_timeout: Duration,
    is_remote_terminal: bool,
    window_id: u64,
    activation_script: Vec<String>,
    path_style: PathStyle,
}

impl TerminalCloneTemplate {
    pub fn build(
        self,
        working_directory: Option<PathBuf>,
        shell: Shell,
        env: HashMap<String, String>,
        cx: &App,
    ) -> Task<Result<TerminalBuilder>> {
        TerminalBuilder::new(
            working_directory,
            TerminalMode::interactive(),
            shell,
            env,
            self.cursor_shape,
            self.alternate_scroll,
            self.max_scroll_history_lines,
            self.path_hyperlink_regexes,
            self.path_hyperlink_timeout,
            self.is_remote_terminal,
            self.window_id,
            cx,
            self.activation_script,
            self.path_style,
        )
    }
}

const TASK_DELIMITER: &str = "⏵ ";
fn task_summary(task: &TaskState, exit_status: Option<ExitStatus>) -> (bool, String, String) {
    let escaped_full_label = task
        .spawned_task
        .full_label
        .replace("\r\n", "\r")
        .replace('\n', "\r");
    let task_label = |suffix: &str| format!("{TASK_DELIMITER}Task `{escaped_full_label}` {suffix}");
    let (success, task_line) = match exit_status {
        Some(status) => {
            let code = status.code();
            #[cfg(unix)]
            let signal = status.signal();
            #[cfg(not(unix))]
            let signal: Option<i32> = None;

            match (code, signal) {
                (Some(0), _) => (true, task_label("finished successfully")),
                (Some(code), _) => (
                    false,
                    task_label(&format!("finished with exit code: {code}")),
                ),
                (None, Some(signal)) => (
                    false,
                    task_label(&format!("terminated by signal: {signal}")),
                ),
                (None, None) => (false, task_label("finished")),
            }
        }
        None => (false, task_label("finished")),
    };
    let escaped_command_label = task
        .spawned_task
        .command_label
        .replace("\r\n", "\r")
        .replace('\n', "\r");
    let command_line = format!("{TASK_DELIMITER}Command: {escaped_command_label}");
    (success, task_line, command_line)
}

/// Converts bare LFs into CRLFs so output captured from a pipe (rather than a
/// PTY) wraps correctly in Ghostty. A PTY's line discipline performs this
/// `ONLCR` translation for us; piped output (e.g. `ls` run outside a PTY) only
/// emits `\n`, which moves Ghostty's cursor down without returning it to
/// column zero and makes the rendered output look misaligned. Ghostty has no
/// setting for this, so we insert a `\r` before each `\n` that lacks one.
fn convert_lf_to_crlf(bytes: &[u8], previous_byte_was_cr: &mut bool) -> Vec<u8> {
    let mut converted = Vec::with_capacity(bytes.len());
    for &byte in bytes {
        if byte == b'\n' && !*previous_byte_was_cr {
            converted.push(b'\r');
        }
        converted.push(byte);
        *previous_byte_was_cr = byte == b'\r';
    }
    converted
}

/// Owns a non-PTY task subprocess and the background task pumping its output
/// into the terminal emulator. Used by headless hosts (e.g. the eval CLI) where
/// PTY allocation fails with `ENOTTY`. Dropping this kills the child.
struct SubprocessHandle {
    child: Arc<parking_lot::Mutex<Option<util::process::Child>>>,
    _reader: Task<()>,
}

impl SubprocessHandle {
    fn kill(&self) {
        if let Some(child) = self.child.lock().as_mut() {
            child.kill().log_err();
        }
    }
}

/// Spawns `program`/`args` as a plain subprocess with piped stdout/stderr and
/// drives its output into `terminal` (Ghostty), mirroring what
/// `ghostty::spawn_pty`'s parser thread does for a real PTY but without one.
/// Used when [`HeadlessTerminal`] is enabled.
fn spawn_task_subprocess(
    program: String,
    args: Vec<String>,
    env: HashMap<String, String>,
    working_directory: Option<PathBuf>,
    terminal: Arc<parking_lot::Mutex<ghostty::GhosttyTerminal>>,
    events_tx: futures::channel::mpsc::UnboundedSender<PtyEvent>,
    executor: &BackgroundExecutor,
) -> Result<SubprocessHandle> {
    use futures::io::AsyncReadExt as _;
    use std::process::Stdio;

    let mut command = util::command::new_std_command(&program);
    command.args(&args);
    command.envs(&env);
    if let Some(directory) = &working_directory {
        command.current_dir(directory);
    }

    let mut child =
        util::process::Child::spawn(command, Stdio::null(), Stdio::piped(), Stdio::piped())?;
    let stdout = child.stdout.take();
    let stderr = child.stderr.take();
    let child = Arc::new(parking_lot::Mutex::new(Some(child)));

    let reader = executor.spawn({
        let child = child.clone();
        let executor = executor.clone();
        async move {
            // stdout and stderr are pumped concurrently, each through its own
            // reader; the shared terminal mutex serializes grid mutation.
            type BoxedReader = Box<dyn futures::io::AsyncRead + Unpin + Send>;
            let pump = |reader: Option<BoxedReader>| {
                let terminal = terminal.clone();
                let events_tx = events_tx.clone();
                async move {
                    let Some(mut reader) = reader else { return };
                    let mut buffer = [0u8; 8192];
                    let mut previous_byte_was_cr = false;
                    loop {
                        match reader.read(&mut buffer).await {
                            Ok(0) => return,
                            Err(error) => {
                                log::warn!("failed to read subprocess output: {error}");
                                return;
                            }
                            Ok(count) => {
                                let converted =
                                    convert_lf_to_crlf(&buffer[..count], &mut previous_byte_was_cr);
                                if !ghostty::write_pty_output_to_ghostty(
                                    &converted, &terminal, &events_tx, false,
                                ) {
                                    return;
                                }
                            }
                        }
                    }
                }
            };
            let stdout = stdout.map(|reader| Box::new(reader) as BoxedReader);
            let stderr = stderr.map(|reader| Box::new(reader) as BoxedReader);
            futures::future::join(pump(stdout), pump(stderr)).await;

            // Both pipes are closed, so the child has exited or is about to.
            // Poll for its status without holding the lock across an await.
            let status = loop {
                let status = match child.lock().as_mut() {
                    Some(child) => match child.try_status() {
                        Ok(status) => status,
                        Err(error) => {
                            log::warn!("failed to get subprocess exit status: {error}");
                            break None;
                        }
                    },
                    None => Some(ExitStatus::default()),
                };
                match status {
                    Some(status) => break Some(status),
                    None => executor.timer(Duration::from_millis(20)).await,
                }
            };
            child.lock().take();
            let event = match status {
                Some(status) => TerminalBackendEvent::ChildExit(status),
                None => TerminalBackendEvent::Exit,
            };
            events_tx.unbounded_send(PtyEvent::Event(event)).ok();
        }
    });

    Ok(SubprocessHandle {
        child,
        _reader: reader,
    })
}

impl Drop for Terminal {
    fn drop(&mut self) {
        if let Some(subprocess) = self.subprocess.take() {
            subprocess.kill();
        }
        self.release_pty_resources();
    }
}

impl EventEmitter<Event> for Terminal {}

fn normalize_path_command_name(command: &str) -> Option<String> {
    const MAX_COMMAND_NAME_LENGTH: usize = 64;

    let command = command.trim();
    if command.is_empty()
        || command.len() > MAX_COMMAND_NAME_LENGTH
        || command.starts_with('.')
        || command.starts_with('-')
        || command.contains('/')
        || command.contains('\\')
    {
        return None;
    }

    let mut command = command.to_ascii_lowercase();
    for suffix in [".exe", ".cmd", ".bat", ".ps1"] {
        if command.ends_with(suffix) {
            command.truncate(command.len() - suffix.len());
            break;
        }
    }

    if command.is_empty()
        || !command.chars().all(|character| {
            character.is_ascii_alphanumeric() || matches!(character, '-' | '_' | '.')
        })
    {
        return None;
    }

    Some(command)
}

fn foreground_process_command_from_argv(argv: &[String]) -> Option<String> {
    let command = argv
        .first()
        .and_then(|command| normalize_path_command_name(command));

    if !matches!(
        command.as_deref(),
        Some("node" | "python" | "python3" | "bun" | "deno")
    ) {
        return command;
    }

    argv.iter()
        .skip(1)
        .filter_map(|argument| normalize_script_command_name(argument))
        .next()
        .or(command)
}

fn normalize_script_command_name(argument: &str) -> Option<String> {
    let path = Path::new(argument);
    let file_stem = path
        .file_stem()
        .and_then(|file_stem| file_stem.to_str())
        .and_then(normalize_path_command_name)?;

    if file_stem != "index" {
        return Some(file_stem);
    }

    path.parent()
        .and_then(|parent| parent.parent())
        .and_then(|package_path| package_path.file_name())
        .and_then(|package_name| package_name.to_str())
        .map(|package_name| package_name.trim_suffix("-cli"))
        .and_then(normalize_path_command_name)
}

fn content_index_for_mouse(pos: GpuiPoint<Pixels>, terminal_bounds: &TerminalBounds) -> usize {
    let col = (pos.x / terminal_bounds.cell_width()).round() as usize;
    let clamped_col = min(col, terminal_bounds.num_columns().saturating_sub(1));
    let row = (pos.y / terminal_bounds.line_height()).round() as usize;
    let clamped_row = min(row, terminal_bounds.num_lines().saturating_sub(1));
    clamped_row * terminal_bounds.num_columns() + clamped_col
}

/// Converts an 8 bit ANSI color to its GPUI equivalent.
/// Accepts `usize` for compatibility with the `alacritty::Colors` interface,
/// Other than that use case, should only be called with values in the `[0,255]` range
pub fn get_color_at_index(index: usize, theme: &Theme) -> Hsla {
    let colors = theme.colors();

    match index {
        // 0-15 are the same as the named colors above
        0 => colors.terminal_ansi_black,
        1 => colors.terminal_ansi_red,
        2 => colors.terminal_ansi_green,
        3 => colors.terminal_ansi_yellow,
        4 => colors.terminal_ansi_blue,
        5 => colors.terminal_ansi_magenta,
        6 => colors.terminal_ansi_cyan,
        7 => colors.terminal_ansi_white,
        8 => colors.terminal_ansi_bright_black,
        9 => colors.terminal_ansi_bright_red,
        10 => colors.terminal_ansi_bright_green,
        11 => colors.terminal_ansi_bright_yellow,
        12 => colors.terminal_ansi_bright_blue,
        13 => colors.terminal_ansi_bright_magenta,
        14 => colors.terminal_ansi_bright_cyan,
        15 => colors.terminal_ansi_bright_white,
        // 16-231 are a 6x6x6 RGB color cube, mapped to 0-255 using steps defined by XTerm.
        // See: https://github.com/xterm-x11/xterm-snapshots/blob/master/256colres.pl
        16..=231 => {
            let (r, g, b) = rgb_for_index(index as u8);
            rgba_color(
                if r == 0 { 0 } else { r * 40 + 55 },
                if g == 0 { 0 } else { g * 40 + 55 },
                if b == 0 { 0 } else { b * 40 + 55 },
            )
        }
        // 232-255 are a 24-step grayscale ramp from (8, 8, 8) to (238, 238, 238).
        232..=255 => {
            let i = index as u8 - 232; // Align index to 0..24
            let value = i * 10 + 8;
            rgba_color(value, value, value)
        }
        // For compatibility with the alacritty::Colors interface
        // See: https://github.com/alacritty/alacritty/blob/master/alacritty_terminal/src/term/color.rs
        256 => colors.terminal_foreground,
        257 => colors.terminal_background,
        258 => theme.players().local().cursor,
        259 => colors.terminal_ansi_dim_black,
        260 => colors.terminal_ansi_dim_red,
        261 => colors.terminal_ansi_dim_green,
        262 => colors.terminal_ansi_dim_yellow,
        263 => colors.terminal_ansi_dim_blue,
        264 => colors.terminal_ansi_dim_magenta,
        265 => colors.terminal_ansi_dim_cyan,
        266 => colors.terminal_ansi_dim_white,
        267 => colors.terminal_bright_foreground,
        268 => colors.terminal_ansi_black, // 'Dim Background', non-standard color

        _ => black(),
    }
}

/// Generates the RGB channels in [0, 5] for a given index into the 6x6x6 ANSI color cube.
///
/// See: [8 bit ANSI color](https://en.wikipedia.org/wiki/ANSI_escape_code#8-bit).
///
/// Wikipedia gives a formula for calculating the index for a given color:
///
/// ```text
/// index = 16 + 36 × r + 6 × g + b (0 ≤ r, g, b ≤ 5)
/// ```
///
/// This function does the reverse, calculating the `r`, `g`, and `b` components from a given index.
fn rgb_for_index(i: u8) -> (u8, u8, u8) {
    debug_assert!((16..=231).contains(&i));
    let i = i - 16;
    let r = (i - (i % 36)) / 36;
    let g = ((i % 36) - (i % 6)) / 6;
    let b = (i % 36) % 6;
    (r, g, b)
}

pub fn rgba_color(r: u8, g: u8, b: u8) -> Hsla {
    Rgba {
        r: (r as f32 / 255.),
        g: (g as f32 / 255.),
        b: (b as f32 / 255.),
        a: 1.,
    }
    .into()
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use super::*;
    use crate::{
        Cell, Content, IndexedCell, TerminalBounds, TerminalBuilder, content_index_for_mouse,
        rgb_for_index,
    };
    use collections::HashMap;
    use gpui::{
        ClipboardItem, Entity, Modifiers, MouseButton, MouseDownEvent, MouseUpEvent, Pixels,
        ScrollDelta, TestAppContext, VisualContext, VisualTestContext, bounds, point, size,
    };
    use parking_lot::Mutex;
    use rand::{Rng, distr, rngs::StdRng};
    use task::{Shell, ShellBuilder};

    #[test]
    fn test_init_command_startup_marker_commands_do_not_contain_marker() {
        let marker_id = 42;
        let marker = init_command_startup_marker(marker_id);

        for shell_kind in [
            ShellKind::Posix,
            ShellKind::Csh,
            ShellKind::Tcsh,
            ShellKind::Rc,
            ShellKind::Fish,
            ShellKind::PowerShell,
            ShellKind::Pwsh,
            ShellKind::Nushell,
            ShellKind::Cmd,
            ShellKind::Xonsh,
            ShellKind::Elvish,
        ] {
            let command = init_command_startup_marker_command(shell_kind, marker_id);
            assert!(
                !command.contains(&marker),
                "startup marker command for {shell_kind:?} should not contain the full marker, got {command:?}"
            );
        }
    }

    #[gpui::test]
    async fn test_init_command_startup_marker_ignores_echoed_command(cx: &mut TestAppContext) {
        let terminal = cx.new(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
            .subscribe(cx)
        });
        let marker_id = 4242;
        let marker = init_command_startup_marker(marker_id);
        let command = init_command_startup_marker_command(ShellKind::Posix, marker_id);
        let (startup_tx, startup_rx) = async_channel::bounded(1);

        terminal.update(cx, |terminal, cx| {
            terminal.init_command_startup_marker = Some(marker.clone());
            terminal.init_command_startup_tx = Some(startup_tx);
            terminal.write_output(command.as_bytes(), cx);
        });
        assert!(matches!(
            startup_rx.try_recv(),
            Err(async_channel::TryRecvError::Empty)
        ));

        terminal.update(cx, |terminal, cx| {
            terminal.write_output(marker.as_bytes(), cx);
        });
        assert!(startup_rx.try_recv().is_ok());
    }

    #[test]
    fn test_normalize_path_command_name() {
        assert_eq!(normalize_path_command_name("claude"), Some("claude".into()));
        assert_eq!(normalize_path_command_name("Cargo"), Some("cargo".into()));
        assert_eq!(normalize_path_command_name("node.exe"), Some("node".into()));
        assert_eq!(
            normalize_path_command_name("my-agent_cli.1"),
            Some("my-agent_cli.1".into())
        );
        assert_eq!(normalize_path_command_name("./local-agent"), None);
        assert_eq!(normalize_path_command_name("../local-agent"), None);
        assert_eq!(normalize_path_command_name("/usr/local/bin/cargo"), None);
        assert_eq!(
            normalize_path_command_name("target\\debug\\agent.exe"),
            None
        );
        assert_eq!(normalize_path_command_name(".hidden-agent"), None);
        assert_eq!(normalize_path_command_name("agent with spaces"), None);
        assert_eq!(normalize_path_command_name("zsh"), Some("zsh".into()));
        assert_eq!(normalize_path_command_name("-zsh"), None);
        assert_eq!(normalize_path_command_name("pwsh.exe"), Some("pwsh".into()));
    }

    #[test]
    fn test_foreground_process_command_from_interpreter_wrapper() {
        assert_eq!(
            foreground_process_command_from_argv(&[
                "node".to_string(),
                "/opt/homebrew/lib/node_modules/@google/gemini-cli/dist/index.js".to_string(),
            ]),
            Some("gemini".to_string())
        );
        assert_eq!(
            foreground_process_command_from_argv(&[
                "python3".to_string(),
                "/Users/me/.local/bin/codex.py".to_string(),
            ]),
            Some("codex".to_string())
        );
        assert_eq!(
            foreground_process_command_from_argv(&[
                "node".to_string(),
                "/Users/me/private-project/scripts/customer-data-export.js".to_string(),
            ]),
            Some("customer-data-export".to_string())
        );
    }

    #[cfg(not(target_os = "windows"))]
    fn init_test(cx: &mut TestAppContext) {
        cx.update(|cx| {
            let settings_store = settings::SettingsStore::test(cx);
            cx.set_global(settings_store);
            theme_settings::init(theme::LoadThemes::JustBase, cx);
        });
    }

    /// Helper to build a test terminal running a shell command.
    async fn build_test_terminal(
        cx: &mut TestAppContext,
        command: &str,
        args: &[&str],
    ) -> Entity<Terminal> {
        let args: Vec<String> = args.iter().map(|s| s.to_string()).collect();
        let (program, args) =
            ShellBuilder::new(&Shell::System, false).build(Some(command.to_owned()), &args);
        build_test_terminal_with_arguments(cx, program, args).await
    }

    async fn build_test_terminal_with_arguments(
        cx: &mut TestAppContext,
        program: String,
        args: Vec<String>,
    ) -> Entity<Terminal> {
        let mode = TerminalMode::task(SpawnInTerminal {
            command: Some(program.clone()),
            args: args.clone(),
            ..Default::default()
        });
        let builder = cx
            .update(|cx| {
                TerminalBuilder::new(
                    None,
                    mode,
                    task::Shell::WithArguments {
                        program,
                        args,
                        title_override: None,
                    },
                    HashMap::default(),
                    SettingsCursorShape::default(),
                    AlternateScroll::On,
                    None,
                    vec![],
                    Duration::ZERO,
                    false,
                    0,
                    cx,
                    vec![],
                    PathStyle::local(),
                )
            })
            .await
            .unwrap();
        cx.new(|cx| builder.subscribe(cx))
    }

    // the task summary is written after the process exits and must still reach Ghostty.
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[gpui::test]
    async fn test_task_summary_is_visible_after_real_process_exits(cx: &mut TestAppContext) {
        cx.executor().allow_parking();

        let mode = TerminalMode::task(SpawnInTerminal {
            full_label: "my task".to_string(),
            show_summary: true,
            hide: HideStrategy::Never,
            ..Default::default()
        });
        let builder = cx
            .update(|cx| {
                TerminalBuilder::new(
                    None,
                    mode,
                    task::Shell::WithArguments {
                        program: "true".to_string(),
                        args: vec![],
                        title_override: None,
                    },
                    HashMap::default(),
                    SettingsCursorShape::default(),
                    AlternateScroll::On,
                    None,
                    vec![],
                    Duration::ZERO,
                    false,
                    0,
                    cx,
                    vec![],
                    PathStyle::local(),
                )
            })
            .await
            .unwrap();
        let terminal = cx.new(|cx| builder.subscribe(cx));

        let mut content = String::new();
        for _ in 0..300 {
            content = terminal.update(cx, |terminal, _| terminal.get_content());
            if content.contains("finished successfully") {
                break;
            }
            cx.background_executor
                .timer(Duration::from_millis(10))
                .await;
        }

        assert!(
            content.contains("Task `my task` finished successfully"),
            "expected the task summary to be visible in terminal content, got {content:?}"
        );
    }

    /// Builds a non-PTY (`no_pty`) task terminal, exercising the path used by
    /// headless hosts (e.g. the eval CLI) where PTY allocation fails with
    /// `ENOTTY`. The command runs as a plain subprocess whose piped output is
    /// pumped into the emulator.
    #[cfg(not(target_os = "windows"))]
    async fn build_test_subprocess_terminal(
        cx: &mut TestAppContext,
        program: String,
        args: Vec<String>,
    ) -> Entity<Terminal> {
        let mode = TerminalMode::task(SpawnInTerminal {
            command: Some(program.clone()),
            args: args.clone(),
            ..Default::default()
        });
        let builder = cx
            .update(|cx| {
                cx.set_global(HeadlessTerminal(true));
                TerminalBuilder::new(
                    None,
                    mode,
                    task::Shell::WithArguments {
                        program,
                        args,
                        title_override: None,
                    },
                    HashMap::default(),
                    SettingsCursorShape::default(),
                    AlternateScroll::On,
                    None,
                    vec![],
                    Duration::ZERO,
                    false,
                    0,
                    cx,
                    vec![],
                    PathStyle::local(),
                )
            })
            .await
            .unwrap();
        cx.new(|cx| builder.subscribe(cx))
    }

    #[test]
    fn test_convert_lf_to_crlf_preserves_split_crlf() {
        let mut previous_byte_was_cr = false;
        assert_eq!(
            convert_lf_to_crlf(b"one\n", &mut previous_byte_was_cr),
            b"one\r\n"
        );
        assert!(!previous_byte_was_cr);

        let mut previous_byte_was_cr = false;
        assert_eq!(
            convert_lf_to_crlf(b"two\r", &mut previous_byte_was_cr),
            b"two\r"
        );
        assert!(previous_byte_was_cr);
        assert_eq!(
            convert_lf_to_crlf(b"\nthree", &mut previous_byte_was_cr),
            b"\nthree"
        );
        assert!(!previous_byte_was_cr);
    }

    /// Regression test for the agent terminal failing with `Not a tty (os error
    /// 25)` in headless/eval sandboxes: a `no_pty` task terminal must run
    /// without a PTY, capture stdout, and report its exit status.
    #[cfg(not(target_os = "windows"))]
    #[gpui::test]
    async fn test_no_pty_task_terminal_captures_output(cx: &mut TestAppContext) {
        cx.executor().allow_parking();

        let (program, args) = ShellBuilder::new(&Shell::System, false)
            .non_interactive()
            .build(Some("echo hello-from-subprocess".to_owned()), &[]);
        let terminal = build_test_subprocess_terminal(cx, program, args).await;

        assert!(
            !terminal.update(cx, |term, _| term.is_pty()),
            "no_pty terminal should not be PTY-backed"
        );
        let exit_status =
            terminal.read_with(cx, |terminal, cx| terminal.wait_for_completed_task(cx));
        assert_eq!(exit_status.await, Some(ExitStatus::default()));
        assert_content_eventually(&terminal, "hello-from-subprocess", cx).await;
        terminal.update(cx, |terminal, cx| {
            assert!(terminal.replace_display_output(b"replacement", cx).is_err());
            assert!(terminal.get_content().contains("hello-from-subprocess"));
        });
    }

    fn init_terminal_test(cx: &mut TestAppContext, output: &[u8]) -> Entity<Terminal> {
        cx.update(|cx| {
            let settings_store = settings::SettingsStore::test(cx);
            cx.set_global(settings_store);
        });

        let terminal = cx.new(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
            .subscribe(cx)
        });

        terminal.update(cx, |terminal, cx| {
            terminal.write_output(output, cx);
        });

        cx.run_until_parked();

        terminal.update(cx, |terminal, cx| {
            terminal.refresh_last_content_from_ghostty(cx);

            let terminal_bounds = TerminalBounds::new(
                px(20.0),
                px(10.0),
                bounds(point(px(0.0), px(0.0)), size(px(400.0), px(400.0))),
            );
            terminal.last_content.terminal_bounds = terminal_bounds;
            terminal.events.clear();
            terminal.take_pty_write_log();
        });

        terminal
    }

    fn init_terminal_test_with_window<'a>(
        cx: &'a mut TestAppContext,
        initial_content: &[u8],
    ) -> (Entity<Terminal>, &'a mut VisualTestContext) {
        cx.update(|cx| {
            let settings_store = settings::SettingsStore::test(cx);
            cx.set_global(settings_store);
        });

        cx.executor().allow_parking();

        let window = cx.add_empty_window();
        let builder = window.update(|window, cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                None,
                window.window_handle().window_id().as_u64(),
                cx.background_executor(),
                PathStyle::local(),
            )
        });
        let terminal = window.new(|cx| builder.subscribe(cx));

        terminal.update(window, |term, cx| {
            term.write_output(initial_content, cx);
        });

        (terminal, window)
    }

    fn left_mouse_down_at(
        terminal: &mut Terminal,
        position: GpuiPoint<Pixels>,
        cx: &mut Context<Terminal>,
    ) {
        let mouse_down = MouseDownEvent {
            button: MouseButton::Left,
            position,
            modifiers: Modifiers::none(),
            click_count: 1,
            first_mouse: true,
        };
        terminal.mouse_down(&mouse_down, MouseInputMode::ReportToTerminal, cx);
    }

    fn left_mouse_up_at(
        terminal: &mut Terminal,
        position: GpuiPoint<Pixels>,
        cx: &mut Context<Terminal>,
    ) {
        let mouse_up = MouseUpEvent {
            button: MouseButton::Left,
            position,
            modifiers: Modifiers::none(),
            click_count: 1,
        };
        terminal.mouse_up(&mouse_up, MouseInputMode::ReportToTerminal, cx);
    }

    fn left_mouse_drag_to(
        terminal: &mut Terminal,
        position: GpuiPoint<Pixels>,
        cx: &mut Context<Terminal>,
    ) {
        let region = terminal.last_content.terminal_bounds.bounds;
        let drag_event = MouseMoveEvent {
            position,
            pressed_button: Some(MouseButton::Left),
            modifiers: Modifiers::none(),
        };
        terminal.mouse_drag(&drag_event, region, MouseInputMode::ReportToTerminal, cx);
    }

    /// A left click that jitters by a pixel or two (e.g. the window-focusing
    /// click) must not begin a selection, otherwise `copy_on_select` would
    /// overwrite the clipboard. Regression test for #58970.
    #[gpui::test]
    async fn test_terminal_click_jitter_does_not_start_selection(cx: &mut TestAppContext) {
        let terminal = init_terminal_test(cx, b"hello world\r\n");

        terminal.update(cx, |terminal, cx| {
            left_mouse_down_at(terminal, point(px(50.0), px(10.0)), cx);
            terminal.events.clear();

            // One pixel of movement is below the drag threshold.
            left_mouse_drag_to(terminal, point(px(51.0), px(10.0)), cx);

            assert!(
                !terminal
                    .events
                    .iter()
                    .any(|event| matches!(event, InternalEvent::UpdateSelection(_))),
                "a sub-threshold click jitter should not start a selection"
            );
            assert!(terminal.selection_phase == SelectionPhase::Ended);
        });
    }

    /// A deliberate drag past the threshold must still start a selection.
    #[gpui::test]
    async fn test_terminal_deliberate_drag_starts_selection(cx: &mut TestAppContext) {
        let terminal = init_terminal_test(cx, b"hello world\r\n");

        terminal.update(cx, |terminal, cx| {
            left_mouse_down_at(terminal, point(px(50.0), px(10.0)), cx);
            terminal.events.clear();

            // Well beyond the drag threshold.
            left_mouse_drag_to(terminal, point(px(90.0), px(10.0)), cx);

            assert!(
                terminal
                    .events
                    .iter()
                    .any(|event| matches!(event, InternalEvent::UpdateSelection(_))),
                "a deliberate drag should start a selection"
            );
            assert!(terminal.selection_phase == SelectionPhase::Selecting);
        });
    }

    #[cfg(any(target_os = "linux", target_os = "freebsd"))]
    #[gpui::test]
    async fn test_local_selection_does_not_paste_primary_selection(cx: &mut TestAppContext) {
        let terminal = init_terminal_test(cx, b"hello world\r\n");
        terminal.update(cx, |terminal, cx| {
            cx.write_to_primary(ClipboardItem::new_string("primary selection".into()));
            let event = MouseDownEvent {
                button: MouseButton::Middle,
                position: point(px(50.), px(10.)),
                modifiers: Modifiers::none(),
                click_count: 1,
                first_mouse: true,
            };
            terminal.mouse_down(&event, MouseInputMode::LocalSelection, cx);
            assert!(terminal.take_input_log().is_empty());
            assert!(terminal.take_pty_write_log().is_empty());

            terminal.mouse_down(&event, MouseInputMode::ReportToTerminal, cx);
            assert_eq!(
                terminal.take_input_log(),
                vec![b"primary selection".to_vec()]
            );
            assert_eq!(
                terminal.take_pty_write_log(),
                vec![b"primary selection".to_vec()]
            );
        });
    }

    #[gpui::test]
    async fn test_url_at_position_finds_links_without_a_modifier(cx: &mut TestAppContext) {
        let terminal = init_terminal_test(
            cx,
            b"Visit \x1b]8;;https://zed.dev/\x1b\\here\x1b]8;;\x1b\\ now\r\nsee https://example.com/docs\r\n",
        );
        terminal.update(cx, |terminal, _| {
            assert_eq!(
                terminal.url_at_position(point(px(70.), px(5.))).as_deref(),
                Some("https://zed.dev/")
            );
            assert_eq!(
                terminal
                    .url_at_position(point(px(100.), px(25.)))
                    .as_deref(),
                Some("https://example.com/docs")
            );
            assert_eq!(terminal.url_at_position(point(px(10.), px(5.))), None);
        });
    }

    #[gpui::test]
    async fn test_plain_click_opens_osc8_hyperlink(cx: &mut TestAppContext) {
        let terminal = init_terminal_test(
            cx,
            b"Visit \x1b]8;;https://zed.dev/\x1b\\here\x1b]8;;\x1b\\ now\r\n",
        );
        terminal.update(cx, |terminal, cx| {
            let link_position = point(px(70.), px(5.));
            left_mouse_down_at(terminal, link_position, cx);
            left_mouse_up_at(terminal, link_position, cx);
        });
        assert_eq!(cx.opened_url().as_deref(), Some("https://zed.dev/"));
    }

    #[gpui::test]
    async fn test_local_selection_scrolls_without_terminal_reports(cx: &mut TestAppContext) {
        let mut output = Vec::new();
        output.extend_from_slice(b"\x1b[?1002h\x1b[?1006h");
        for line in 0..80 {
            output.extend_from_slice(format!("scrollback line {line}\r\n").as_bytes());
        }
        let (terminal, cx) = init_terminal_test_with_window(cx, &output);
        cx.run_until_parked();

        cx.update_window_entity(&terminal, |terminal, window, cx| {
            terminal.sync(MouseInputMode::ReportToTerminal, window, cx);
            assert!(terminal.last_content.mode.intersects(Modes::MOUSE_MODE));
            assert_eq!(terminal.last_content.display_offset, 0);

            let scroll_event = ScrollEvent {
                position: point(px(50.0), px(10.0)),
                delta: ScrollDelta::Lines(point(0.0, 1.0)),
                ..Default::default()
            };

            terminal.scroll_wheel(&scroll_event, 1.0, MouseInputMode::LocalSelection);
            terminal.sync(MouseInputMode::ReportToTerminal, window, cx);
            assert!(terminal.last_content.display_offset > 0);
            assert!(terminal.take_input_log().is_empty());
            assert!(terminal.take_pty_write_log().is_empty());

            terminal.scroll_wheel(&scroll_event, 1.0, MouseInputMode::ReportToTerminal);
            assert!(!terminal.take_pty_write_log().is_empty());

            terminal.write_output(b"\x1b[?1049h\x1b[?1007h", cx);
        });
        cx.run_until_parked();

        cx.update_window_entity(&terminal, |terminal, window, cx| {
            terminal.sync(MouseInputMode::ReportToTerminal, window, cx);
            assert!(
                terminal
                    .last_content
                    .mode
                    .contains(Modes::ALT_SCREEN | Modes::ALTERNATE_SCROLL)
            );
            assert_eq!(terminal.last_content.display_offset, 0);

            let scroll_event = ScrollEvent {
                position: point(px(50.0), px(10.0)),
                delta: ScrollDelta::Lines(point(0.0, 1.0)),
                ..Default::default()
            };
            terminal.scroll_wheel(&scroll_event, 1.0, MouseInputMode::LocalSelection);
            terminal.sync(MouseInputMode::ReportToTerminal, window, cx);
            assert_eq!(terminal.last_content.display_offset, 0);
            assert!(terminal.take_input_log().is_empty());
            assert!(terminal.take_pty_write_log().is_empty());
        });
    }

    /// With mouse tracking active (e.g. htop), Shift is the escape hatch to
    /// select terminal text. Shift+drag must start a selection rather than being
    /// swallowed as a "extend existing selection" no-op. Regression test for #60254.
    #[gpui::test]
    async fn test_terminal_shift_drag_selects_while_mouse_tracking(cx: &mut TestAppContext) {
        // `?1002h` enables button-event mouse tracking, `?1006h` selects SGR encoding.
        let terminal = init_terminal_test(cx, b"\x1b[?1002h\x1b[?1006hhello world\r\n");

        terminal.update(cx, |terminal, cx| {
            assert!(
                terminal.last_content.mode.intersects(Modes::MOUSE_MODE),
                "mouse tracking should be active"
            );

            let shift = Modifiers {
                shift: true,
                ..Modifiers::none()
            };
            terminal.mouse_down(
                &MouseDownEvent {
                    button: MouseButton::Left,
                    position: point(px(50.0), px(10.0)),
                    modifiers: shift,
                    click_count: 1,
                    first_mouse: true,
                },
                MouseInputMode::ReportToTerminal,
                cx,
            );

            // With no selection yet, the shift press must anchor a new selection
            // so the following drag has something to extend.
            assert!(
                terminal
                    .events
                    .iter()
                    .any(|event| matches!(event, InternalEvent::SetSelection(Some(_)))),
                "shift+click with no existing selection should anchor a selection"
            );
            terminal.events.clear();

            let region = terminal.last_content.terminal_bounds.bounds;
            terminal.mouse_drag(
                &MouseMoveEvent {
                    position: point(px(90.0), px(10.0)),
                    pressed_button: Some(MouseButton::Left),
                    modifiers: shift,
                },
                region,
                MouseInputMode::ReportToTerminal,
                cx,
            );

            assert!(
                terminal
                    .events
                    .iter()
                    .any(|event| matches!(event, InternalEvent::UpdateSelection(_))),
                "shift+drag should extend the selection while mouse tracking is active"
            );
            assert!(terminal.selection_phase == SelectionPhase::Selecting);
        });
    }

    /// Shift+click with a selection already on screen must keep extending it
    /// (the behavior added in #25143), not re-anchor a fresh one.
    #[gpui::test]
    async fn test_terminal_shift_click_extends_existing_selection(cx: &mut TestAppContext) {
        let terminal = init_terminal_test(cx, b"hello world\r\n");

        terminal.update(cx, |terminal, cx| {
            // A visible selection, as a sync would have populated in production.
            terminal.last_content.selection = Some(SelectionRange {
                start: Point::new(0, 0),
                end: Point::new(0, 5),
                is_block: false,
            });
            terminal.events.clear();

            terminal.mouse_down(
                &MouseDownEvent {
                    button: MouseButton::Left,
                    position: point(px(90.0), px(10.0)),
                    modifiers: Modifiers {
                        shift: true,
                        ..Modifiers::none()
                    },
                    click_count: 1,
                    first_mouse: true,
                },
                MouseInputMode::ReportToTerminal,
                cx,
            );

            assert!(
                terminal
                    .events
                    .iter()
                    .any(|event| matches!(event, InternalEvent::UpdateSelection(_))),
                "shift+click with an existing selection should extend it"
            );
            assert!(
                !terminal
                    .events
                    .iter()
                    .any(|event| matches!(event, InternalEvent::SetSelection(Some(_)))),
                "shift+click should extend, not re-anchor, an existing selection"
            );
        });
    }

    #[gpui::test]
    async fn test_basic_terminal(cx: &mut TestAppContext) {
        cx.executor().allow_parking();

        let terminal = build_test_terminal(cx, "echo", &["hello"]).await;
        let exit_status =
            terminal.read_with(cx, |terminal, cx| terminal.wait_for_completed_task(cx));
        assert_eq!(exit_status.await, Some(ExitStatus::default()));
        assert_content_eventually(&terminal, "hello", cx).await;

        // inject output through the display-only path.
        terminal.update(cx, |term, cx| {
            term.write_output(b"\nfrom_injection", cx);
        });

        let content_after = terminal.update(cx, |term, _| term.get_content());
        assert!(
            content_after.contains("from_injection"),
            "expected injected output to appear, got: {content_after}"
        );
    }

    // the PNG decoder is thread-local, so PNG data must decode on the PTY parser thread.
    #[gpui::test]
    async fn test_kitty_image_placement_via_real_pty(cx: &mut TestAppContext) {
        cx.executor().allow_parking();

        // a 1x1 PNG scaled to 10x4 cells.
        let escape: &[u8] = b"\x1b_Ga=T,f=100,c=10,r=4,q=1;iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR4nGP4z8DwHwAFAAH/iZk9HQAAAABJRU5ErkJggg==\x1b\\";
        let path = std::env::temp_dir().join("zed_kitty_test_payload.bin");
        std::fs::write(&path, escape).unwrap();

        let terminal = build_test_terminal(cx, "cat", &[path.to_str().unwrap()]).await;

        // set cell pixel sizes explicitly, since no window lays out this terminal.
        terminal
            .update(cx, |term, _| {
                term.ghostty
                    .as_ref()
                    .map(|ghostty| ghostty.lock().resize(TerminalBounds::default()))
            })
            .unwrap()
            .unwrap();

        let mut placements = Vec::new();
        for _ in 0..300 {
            placements = terminal
                .update(cx, |term, _| {
                    term.ghostty
                        .as_ref()
                        .map(|ghostty| ghostty.lock().image_placements())
                })
                .unwrap()
                .unwrap();
            if !placements.is_empty() {
                break;
            }
            cx.background_executor
                .timer(Duration::from_millis(10))
                .await;
        }

        assert_eq!(placements.len(), 1, "expected one image placement");
        assert_eq!(placements[0].pixel_width, 50);
        assert_eq!(placements[0].pixel_height, 20);
        assert_eq!(
            (placements[0].image_width, placements[0].image_height),
            (1, 1),
            "a scaled placement keeps the size of its image"
        );
        assert_eq!(placements[0].source.size, gpui::size(1, 1));
        assert_eq!(placements[0].data.len(), 4);
    }

    // text written after an image must land below it.
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[gpui::test]
    async fn test_cursor_row_after_image_placement(cx: &mut TestAppContext) {
        cx.executor().allow_parking();

        let escape: &[u8] = b"\x1b_Ga=T,f=100,c=10,r=4,q=1;iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR4nGP4z8DwHwAFAAH/iZk9HQAAAABJRU5ErkJggg==\x1b\\AFTER_IMAGE_TEXT\n";
        let path = std::env::temp_dir().join("zed_kitty_cursor_debug_payload.bin");
        std::fs::write(&path, escape).unwrap();

        let terminal = build_test_terminal(cx, "cat", &[path.to_str().unwrap()]).await;

        terminal
            .update(cx, |term, _| {
                term.ghostty
                    .as_ref()
                    .map(|ghostty| ghostty.lock().resize(TerminalBounds::default()))
            })
            .unwrap()
            .unwrap();

        let mut placements = Vec::new();
        for _ in 0..300 {
            placements = terminal
                .update(cx, |term, _| {
                    term.ghostty
                        .as_ref()
                        .map(|ghostty| ghostty.lock().image_placements())
                })
                .unwrap()
                .unwrap();
            if !placements.is_empty() {
                break;
            }
            cx.background_executor
                .timer(Duration::from_millis(10))
                .await;
        }
        assert_eq!(placements.len(), 1);
        let image_bottom_row = placements[0].viewport_row + 4; // r=4 rows tall

        // let the trailing text settle.
        let mut cursor_row = None;
        for _ in 0..300 {
            cursor_row = terminal.update(cx, |term, _| {
                let ghostty = term.ghostty.as_ref()?;
                let mut ghostty = ghostty.lock();
                let (_, _, display_offset) = ghostty.build_content().ok()?;
                let metadata = ghostty.content_metadata(display_offset, None).ok()?;
                Some(metadata.cursor.point.line)
            });
            if cursor_row == Some(image_bottom_row) {
                break;
            }
            cx.background_executor
                .timer(Duration::from_millis(10))
                .await;
        }

        assert_eq!(
            cursor_row,
            Some(image_bottom_row),
            "ghostty's cursor should land exactly on the row after the image (viewport_row + rows)"
        );
    }

    // a cursor scrolled out of the viewport must be hidden.
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[gpui::test]
    async fn test_cursor_hidden_when_scrolled_out_of_viewport(cx: &mut TestAppContext) {
        cx.executor().allow_parking();

        // print enough lines to create scrollback.
        let mut script = String::new();
        for i in 0..60 {
            script.push_str(&format!("printf 'LINE_{i}\\n'\n"));
        }
        let path = std::env::temp_dir().join("zed_scroll_test.sh");
        std::fs::write(&path, script).unwrap();

        let terminal = build_test_terminal(cx, "bash", &[path.to_str().unwrap()]).await;

        let bounds = TerminalBounds::new(
            px(20.),
            px(10.),
            gpui::Bounds {
                origin: gpui::Point::default(),
                size: gpui::Size {
                    width: px(800.),
                    height: px(200.), // 10 rows
                },
            },
        );
        terminal
            .update(cx, |term, _| {
                term.ghostty
                    .as_ref()
                    .map(|ghostty| ghostty.lock().resize(bounds))
            })
            .unwrap()
            .unwrap();

        // wait until all 60 lines have landed.
        let mut shape_before = None;
        for _ in 0..300 {
            let (row, shape) = terminal.update(cx, |term, _| {
                let metadata = term.ghostty.as_ref().and_then(|ghostty| {
                    let mut ghostty = ghostty.lock();
                    let (_, _, display_offset) = ghostty.build_content().ok()?;
                    ghostty.content_metadata(display_offset, None).ok()
                });
                (
                    metadata.as_ref().map(|m| m.cursor.point.line),
                    metadata.map(|m| m.cursor.shape),
                )
            });
            shape_before = shape;
            if row == Some(9) {
                break;
            }
            cx.background_executor
                .timer(Duration::from_millis(10))
                .await;
        }
        assert_ne!(
            shape_before,
            Some(CursorShape::Hidden),
            "cursor should be visible while following live output"
        );

        let shape_after_scroll = terminal.update(cx, |term, _| {
            let ghostty = term.ghostty.as_ref()?;
            let mut ghostty = ghostty.lock();
            let lines = ghostty.rows().ok()? as usize;
            ghostty.scroll_viewport(ghostty::ghostty_scroll(Scroll::Delta(5), lines));
            let (_, _, display_offset) = ghostty.build_content().ok()?;
            ghostty
                .content_metadata(display_offset, None)
                .ok()
                .map(|m| m.cursor.shape)
        });
        assert_eq!(
            shape_after_scroll,
            Some(CursorShape::Hidden),
            "cursor scrolled out of the viewport should be hidden, not drawn at a fake position"
        );
    }

    // the cursor row must keep advancing past a second image.
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[gpui::test]
    async fn test_cursor_row_after_repeated_image_placements(cx: &mut TestAppContext) {
        cx.executor().allow_parking();

        let image: &[u8] = b"\x1b_Ga=T,f=100,c=10,r=4,q=1;iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR4nGP4z8DwHwAFAAH/iZk9HQAAAABJRU5ErkJggg==\x1b\\";
        let mut payload = Vec::new();
        payload.extend_from_slice(image);
        payload.extend_from_slice(b"AFTER_FIRST_IMAGE\n");
        payload.extend_from_slice(image);
        payload.extend_from_slice(b"AFTER_SECOND_IMAGE\n");
        let path = std::env::temp_dir().join("zed_kitty_repeated_cursor_payload.bin");
        std::fs::write(&path, &payload).unwrap();

        let terminal = build_test_terminal(cx, "cat", &[path.to_str().unwrap()]).await;

        terminal
            .update(cx, |term, _| {
                term.ghostty
                    .as_ref()
                    .map(|ghostty| ghostty.lock().resize(TerminalBounds::default()))
            })
            .unwrap()
            .unwrap();

        let mut placements = Vec::new();
        for _ in 0..300 {
            placements = terminal
                .update(cx, |term, _| {
                    term.ghostty
                        .as_ref()
                        .map(|ghostty| ghostty.lock().image_placements())
                })
                .unwrap()
                .unwrap();
            if placements.len() >= 2 {
                break;
            }
            cx.background_executor
                .timer(Duration::from_millis(10))
                .await;
        }
        assert_eq!(placements.len(), 2);
        let second_image_bottom_row = placements[1].viewport_row + 4; // r=4 rows tall

        // let the trailing text settle.
        let mut cursor_row = None;
        for _ in 0..300 {
            cursor_row = terminal.update(cx, |term, _| {
                let ghostty = term.ghostty.as_ref()?;
                let mut ghostty = ghostty.lock();
                let (_, _, display_offset) = ghostty.build_content().ok()?;
                let metadata = ghostty.content_metadata(display_offset, None).ok()?;
                Some(metadata.cursor.point.line)
            });
            if cursor_row.is_some_and(|row| row >= second_image_bottom_row) {
                break;
            }
            cx.background_executor
                .timer(Duration::from_millis(10))
                .await;
        }

        assert!(
            cursor_row.is_some_and(|row| row >= second_image_bottom_row),
            "ghostty's cursor ({cursor_row:?}) did not advance past the second image's bottom \
             row ({second_image_bottom_row})"
        );
    }

    // like `build_test_terminal`, but inside `window` so window-dependent methods like `sync` work.
    async fn build_test_terminal_in_window(
        window: &mut VisualTestContext,
        command: &str,
        args: &[&str],
    ) -> Entity<Terminal> {
        let args: Vec<String> = args.iter().map(|s| s.to_string()).collect();
        let (program, args) =
            ShellBuilder::new(&Shell::System, false).build(Some(command.to_owned()), &args);
        let (completion_tx, _completion_rx) = async_channel::unbounded();
        let builder = window
            .update(|_, cx| {
                TerminalBuilder::new(
                    None,
                    TerminalMode::interactive_with_completion(completion_tx),
                    task::Shell::WithArguments {
                        program,
                        args,
                        title_override: None,
                    },
                    HashMap::default(),
                    SettingsCursorShape::default(),
                    AlternateScroll::On,
                    None,
                    vec![],
                    Duration::ZERO,
                    false,
                    0,
                    cx,
                    vec![],
                    PathStyle::local(),
                )
            })
            .await
            .unwrap();
        window.new_window_entity(|_, cx| builder.subscribe(cx))
    }

    // the drawn cursor must land at or past the bottom of every image through the full `sync`
    // path.
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[gpui::test]
    async fn test_drawn_cursor_row_after_repeated_image_placements(cx: &mut TestAppContext) {
        cx.executor().allow_parking();

        let image: &[u8] = b"\x1b_Ga=T,f=100,c=10,r=4,q=1;iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR4nGP4z8DwHwAFAAH/iZk9HQAAAABJRU5ErkJggg==\x1b\\";
        let mut payload = Vec::new();
        payload.extend_from_slice(image);
        payload.extend_from_slice(b"AFTER_FIRST_IMAGE\n");
        payload.extend_from_slice(image);
        payload.extend_from_slice(b"AFTER_SECOND_IMAGE\n");
        let path = std::env::temp_dir().join("zed_kitty_drawn_cursor_payload.bin");
        std::fs::write(&path, &payload).unwrap();

        let window = cx.add_empty_window();
        let terminal =
            build_test_terminal_in_window(window, "cat", &[path.to_str().unwrap()]).await;

        // narrow enough that the image reaches near the right margin, where the cursor query of
        // Ghostty has undercounted.
        let bounds = TerminalBounds::new(
            px(20.),
            px(10.),
            gpui::Bounds {
                origin: gpui::Point::default(),
                size: gpui::Size {
                    width: px(120.),  // 12 columns
                    height: px(600.), // 30 rows
                },
            },
        );
        window.update_window_entity(&terminal, |term, _, _| {
            term.ghostty
                .as_ref()
                .map(|ghostty| ghostty.lock().resize(bounds))
        });

        let mut placements = Vec::new();
        for _ in 0..300 {
            window.update_window_entity(&terminal, |term, window, cx| {
                term.sync(MouseInputMode::ReportToTerminal, window, cx);
            });
            placements = terminal.read_with(window, |term, _| term.last_content.images.clone());
            if placements.len() >= 2 {
                break;
            }
            window
                .background_executor
                .timer(Duration::from_millis(10))
                .await;
        }
        assert_eq!(placements.len(), 2);
        let second_image_bottom_row = placements[1].viewport_row + 4; // r=4 rows tall

        // let the trailing text settle and sync once more.
        window
            .background_executor
            .timer(Duration::from_millis(50))
            .await;
        window.update_window_entity(&terminal, |term, window, cx| {
            term.sync(MouseInputMode::ReportToTerminal, window, cx);
        });

        let drawn_cursor_row =
            terminal.read_with(window, |term, _| term.last_content.cursor.point.line);

        assert!(
            drawn_cursor_row >= second_image_bottom_row,
            "drawn cursor (row {drawn_cursor_row}) is above the second image's bottom row \
             ({second_image_bottom_row}); it would be rendered on top of the image instead of \
             below it"
        );
    }

    // images shift with the scrolled content and disappear once scrolled past.
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[gpui::test]
    async fn test_images_scroll_with_content(cx: &mut TestAppContext) {
        cx.executor().allow_parking();

        let image: &[u8] = b"\x1b_Ga=T,f=100,c=10,r=4,q=1;iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR4nGP4z8DwHwAFAAH/iZk9HQAAAABJRU5ErkJggg==\x1b\\";
        let mut payload = Vec::new();
        payload.extend_from_slice(image);
        payload.extend_from_slice(b"\r\n");
        // enough lines to scroll the image into scrollback.
        for i in 0..40 {
            payload.extend_from_slice(format!("LINE_{i}\r\n").as_bytes());
        }
        let path = std::env::temp_dir().join("zed_kitty_scroll_payload.bin");
        std::fs::write(&path, &payload).unwrap();

        let window = cx.add_empty_window();
        let terminal =
            build_test_terminal_in_window(window, "cat", &[path.to_str().unwrap()]).await;

        // tall enough to show the whole image, short enough for 40 lines to scroll it away.
        let bounds = TerminalBounds::new(
            px(20.),
            px(10.),
            gpui::Bounds {
                origin: gpui::Point::default(),
                size: gpui::Size {
                    width: px(200.),
                    height: px(200.), // 10 rows
                },
            },
        );
        window.update_window_entity(&terminal, |term, _, _| {
            term.ghostty
                .as_ref()
                .map(|ghostty| ghostty.lock().resize(bounds))
        });

        // wait for the last line, since the image usually scrolls away before any poll.
        let mut settled = false;
        for _ in 0..300 {
            window.update_window_entity(&terminal, |term, window, cx| {
                term.sync(MouseInputMode::ReportToTerminal, window, cx);
            });
            let content_text = terminal.read_with(window, |term, _| term.get_content());
            if content_text.contains("LINE_39") {
                settled = true;
                break;
            }
            window
                .background_executor
                .timer(Duration::from_millis(10))
                .await;
        }
        assert!(settled, "output did not settle in time");

        // the image lies above the viewport and is not reported.
        let images_after_scroll =
            terminal.read_with(window, |term, _| term.last_content.images.clone());
        assert!(
            images_after_scroll.is_empty(),
            "image should have scrolled out of view, but is still reported at row {:?}",
            images_after_scroll.first().map(|p| p.viewport_row)
        );

        // scrolling to the top brings the image back at row 0.
        window.update_window_entity(&terminal, |term, window, cx| {
            term.scroll_to_top();
            term.sync(MouseInputMode::ReportToTerminal, window, cx);
        });
        window
            .background_executor
            .timer(Duration::from_millis(50))
            .await;
        window.update_window_entity(&terminal, |term, window, cx| {
            term.sync(MouseInputMode::ReportToTerminal, window, cx);
        });
        let images_after_scrollback =
            terminal.read_with(window, |term, _| term.last_content.images.clone());
        assert_eq!(
            images_after_scrollback.len(),
            1,
            "image should reappear once scrolled back to the top"
        );
        assert_eq!(
            images_after_scrollback[0].viewport_row, 0,
            "image printed before any other output should sit at row 0 once scrolled to the top"
        );
    }

    // builds a display-only terminal with `content` written into it.
    fn build_selection_test_terminal(
        window: &mut VisualTestContext,
        content: &[u8],
        expect_content: &str,
    ) -> Entity<Terminal> {
        let terminal = window.new_window_entity(|_, cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
            .subscribe(cx)
        });
        window.update_window_entity(&terminal, |term, window, cx| {
            term.write_output(content, cx);
            term.sync(MouseInputMode::ReportToTerminal, window, cx);
        });
        let content_text = terminal.read_with(window, |term, _| term.get_content());
        assert!(
            content_text.contains(expect_content),
            "expected terminal content to contain {expect_content:?}, got {content_text:?}"
        );
        terminal
    }

    fn mouse_down_at_with_click_count(
        terminal: &mut Terminal,
        position: GpuiPoint<Pixels>,
        click_count: usize,
        cx: &mut Context<Terminal>,
    ) {
        terminal.mouse_down(
            &MouseDownEvent {
                button: MouseButton::Left,
                position,
                modifiers: Modifiers::none(),
                click_count,
                first_mouse: true,
            },
            MouseInputMode::ReportToTerminal,
            cx,
        );
    }

    // a click-drag selects exactly the dragged cells; 5px debug cells keep the math exact.
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[gpui::test]
    async fn test_ghostty_backed_simple_click_drag_selects_text(cx: &mut TestAppContext) {
        cx.executor().allow_parking();
        let window = cx.add_empty_window();
        let terminal = build_selection_test_terminal(window, b"hello world", "hello world");

        window.update_window_entity(&terminal, |term, _, cx| {
            // drag from column 0 to column 4 to select `hello`.
            mouse_down_at_with_click_count(term, point(px(2.), px(2.)), 1, cx);
            left_mouse_drag_to(term, point(px(22.), px(2.)), cx);
        });
        window.update_window_entity(&terminal, |term, window, cx| {
            term.sync(MouseInputMode::ReportToTerminal, window, cx);
        });

        let selection_text =
            terminal.read_with(window, |term, _| term.selection_text().map(str::to_owned));
        assert_eq!(selection_text.as_deref(), Some("hello"));
    }

    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[gpui::test]
    async fn test_ghostty_backed_double_click_selects_word(cx: &mut TestAppContext) {
        cx.executor().allow_parking();
        let window = cx.add_empty_window();
        let terminal = build_selection_test_terminal(window, b"hello world", "hello world");

        window.update_window_entity(&terminal, |term, _, cx| {
            // column 8, inside `world`.
            mouse_down_at_with_click_count(term, point(px(42.), px(2.)), 2, cx);
        });
        window.update_window_entity(&terminal, |term, window, cx| {
            term.sync(MouseInputMode::ReportToTerminal, window, cx);
        });

        let selection_text =
            terminal.read_with(window, |term, _| term.selection_text().map(str::to_owned));
        assert_eq!(selection_text.as_deref(), Some("world"));
    }

    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[gpui::test]
    async fn test_ghostty_backed_double_click_drag_extends_word_selection(cx: &mut TestAppContext) {
        cx.executor().allow_parking();
        let window = cx.add_empty_window();
        let terminal = build_selection_test_terminal(window, b"hello world", "hello world");

        window.update_window_entity(&terminal, |term, _, cx| {
            // double-click `hello` and drag onto `world`.
            mouse_down_at_with_click_count(term, point(px(12.), px(2.)), 2, cx);
            left_mouse_drag_to(term, point(px(42.), px(2.)), cx);
        });
        window.update_window_entity(&terminal, |term, window, cx| {
            term.sync(MouseInputMode::ReportToTerminal, window, cx);
        });

        let selection_text =
            terminal.read_with(window, |term, _| term.selection_text().map(str::to_owned));
        assert_eq!(selection_text.as_deref(), Some("hello world"));
    }

    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[gpui::test]
    async fn test_ghostty_backed_triple_click_drag_extends_line_selection(cx: &mut TestAppContext) {
        cx.executor().allow_parking();
        let window = cx.add_empty_window();
        let terminal = build_selection_test_terminal(
            window,
            b"first line\r\nsecond line\r\nthird line",
            "third line",
        );

        window.update_window_entity(&terminal, |term, _, cx| {
            // triple-click row 1 and drag onto row 2.
            mouse_down_at_with_click_count(term, point(px(12.), px(7.)), 3, cx);
            left_mouse_drag_to(term, point(px(12.), px(12.)), cx);
        });
        window.update_window_entity(&terminal, |term, window, cx| {
            term.sync(MouseInputMode::ReportToTerminal, window, cx);
        });

        let selection_text =
            terminal.read_with(window, |term, _| term.selection_text().map(str::to_owned));
        let selection_text = selection_text.expect("expected a line-range selection");
        assert!(selection_text.contains("second line"));
        assert!(selection_text.contains("third line"));
        assert!(!selection_text.contains("first line"));
    }

    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[gpui::test]
    async fn test_select_all_selects_full_ghostty_content(cx: &mut TestAppContext) {
        cx.executor().allow_parking();
        let window = cx.add_empty_window();
        let terminal = build_selection_test_terminal(
            window,
            b"first line\r\nsecond line\r\nthird line",
            "third line",
        );

        window.update_window_entity(&terminal, |term, _, _| {
            term.select_all();
        });
        window.update_window_entity(&terminal, |term, window, cx| {
            term.sync(MouseInputMode::ReportToTerminal, window, cx);
        });

        let selection_text =
            terminal.read_with(window, |term, _| term.selection_text().map(str::to_owned));
        let selection_text = selection_text.expect("expected select_all to produce a selection");
        assert!(selection_text.contains("first line"));
        assert!(selection_text.contains("second line"));
        assert!(selection_text.contains("third line"));
    }

    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[gpui::test]
    async fn test_find_matches_finds_multiple_matches_including_in_scrollback(
        cx: &mut TestAppContext,
    ) {
        cx.executor().allow_parking();
        let window = cx.add_empty_window();

        let mut payload = Vec::new();
        payload.extend_from_slice(b"NEEDLE first\r\n");
        for i in 0..40 {
            payload.extend_from_slice(format!("filler {i}\r\n").as_bytes());
        }
        payload.extend_from_slice(b"NEEDLE second\r\n");
        let terminal = build_selection_test_terminal(window, &payload, "NEEDLE second");

        let matches = window
            .update_window_entity(&terminal, |term, _, cx| {
                let searcher = Search::new("NEEDLE").unwrap();
                term.find_matches(searcher, cx)
            })
            .await;

        assert_eq!(
            matches.len(),
            2,
            "expected both NEEDLE occurrences to be found"
        );
        let mut sorted = matches;
        sorted.sort_by_key(|range| range.start());
        assert!(
            sorted[0].start().line < sorted[1].start().line,
            "the scrollback match should sort before the later one"
        );
        assert_eq!(sorted[0].start().column, 0);
        assert_eq!(sorted[1].start().column, 0);
    }

    // vi motions must move the rendered cursor, not just the internal one.
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[gpui::test]
    async fn test_ghostty_backed_vi_mode_motion_moves_rendered_cursor(cx: &mut TestAppContext) {
        cx.executor().allow_parking();
        let window = cx.add_empty_window();
        let terminal = build_selection_test_terminal(window, b"hello world", "hello world");

        let initial_cursor = terminal.read_with(window, |term, _| term.last_content.cursor.point);

        window.update_window_entity(&terminal, |term, _, _| {
            term.toggle_vi_mode();
        });
        window.update_window_entity(&terminal, |term, window, cx| {
            term.sync(MouseInputMode::ReportToTerminal, window, cx);
        });
        assert!(terminal.read_with(window, |term, _| term.vi_mode_enabled()));

        // the vi cursor starts at the terminal cursor.
        let cursor_after_toggle =
            terminal.read_with(window, |term, _| term.last_content.cursor.point);
        assert_eq!(cursor_after_toggle, initial_cursor);

        window.update_window_entity(&terminal, |term, _, _| {
            for _ in 0..3 {
                term.vi_motion(&Keystroke::parse("h").unwrap());
            }
        });
        window.update_window_entity(&terminal, |term, window, cx| {
            term.sync(MouseInputMode::ReportToTerminal, window, cx);
        });

        let cursor_after_motion =
            terminal.read_with(window, |term, _| term.last_content.cursor.point);
        assert_eq!(
            cursor_after_motion.column,
            cursor_after_toggle.column.saturating_sub(3),
            "three Left motions should move the rendered cursor three columns left"
        );
        assert_eq!(cursor_after_motion.line, cursor_after_toggle.line);
    }

    // activating a match in vi mode must move the vi cursor and scroll it into view.
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[gpui::test]
    async fn test_ghostty_backed_vi_mode_activate_match_reveals_vi_cursor(cx: &mut TestAppContext) {
        cx.executor().allow_parking();
        let window = cx.add_empty_window();

        let mut payload = Vec::new();
        payload.extend_from_slice(b"NEEDLE\r\n");
        for i in 0..40 {
            payload.extend_from_slice(format!("filler {i}\r\n").as_bytes());
        }
        let terminal = build_selection_test_terminal(window, &payload, "filler 39");

        window.update_window_entity(&terminal, |term, _, _| {
            term.toggle_vi_mode();
        });
        // `toggle_vi_mode` only queues an event, so process it before `activate_match` checks
        // the mode.
        window.update_window_entity(&terminal, |term, window, cx| {
            term.sync(MouseInputMode::ReportToTerminal, window, cx);
        });
        assert!(terminal.read_with(window, |term, _| term.vi_mode_enabled()));

        let matches = window
            .update_window_entity(&terminal, |term, _, cx| {
                let searcher = Search::new("NEEDLE").unwrap();
                term.find_matches(searcher, cx)
            })
            .await;
        assert_eq!(matches.len(), 1);

        window.update_window_entity(&terminal, |term, window, cx| {
            term.matches = matches;
            term.activate_match(0);
            term.sync(MouseInputMode::ReportToTerminal, window, cx);
        });

        let (cursor, display_offset, viewport_lines) = terminal.read_with(window, |term, _| {
            (
                term.last_content.cursor,
                term.last_content.display_offset,
                term.viewport_lines(),
            )
        });
        assert_ne!(
            cursor.shape,
            CursorShape::Hidden,
            "vi cursor should be visible after jumping to a match"
        );
        let rendered_row = cursor.point.line + display_offset as i32;
        assert!(
            (0..viewport_lines as i32).contains(&rendered_row),
            "vi cursor should be scrolled into the visible viewport (0..{viewport_lines}), \
             got rendered_row={rendered_row}"
        );
    }

    // the other hyperlink tests use display-only terminals, which do not exercise OSC 8.
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[gpui::test]
    async fn test_ghostty_backed_osc8_hyperlink_is_found_at_point(cx: &mut TestAppContext) {
        cx.executor().allow_parking();
        let window = cx.add_empty_window();
        let payload = b"click \x1b]8;;https://example.com\x1b\\here\x1b]8;;\x1b\\ end".to_vec();
        let terminal = build_selection_test_terminal(window, &payload, "click here end");

        let hyperlink = window.update_window_entity(&terminal, |term, _, _| {
            // `here` spans columns 6 to 9.
            term.find_hyperlink_at_point(Point::new(0, 8))
        });
        let hyperlink = hyperlink.expect("expected an OSC 8 hyperlink to be found");
        assert_eq!(hyperlink.text, "https://example.com");
        assert!(hyperlink.is_url);
        assert_eq!(hyperlink.range.start(), Point::new(0, 6));
        assert_eq!(hyperlink.range.end(), Point::new(0, 9));

        let miss = window.update_window_entity(&terminal, |term, _, _| {
            term.find_hyperlink_at_point(Point::new(0, 0))
        });
        assert!(
            miss.is_none(),
            "clicking plain text should not find a hyperlink"
        );
    }

    // activating an off-screen match scrolls it into view.
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[gpui::test]
    async fn test_activate_match_scrolls_match_into_view(cx: &mut TestAppContext) {
        cx.executor().allow_parking();

        let mut payload = Vec::new();
        payload.extend_from_slice(b"FIND_ME_MARKER\r\n");
        for i in 0..40 {
            payload.extend_from_slice(format!("LINE_{i}\r\n").as_bytes());
        }
        let path = std::env::temp_dir().join("zed_search_scroll_payload.bin");
        std::fs::write(&path, &payload).unwrap();

        let window = cx.add_empty_window();
        let terminal =
            build_test_terminal_in_window(window, "cat", &[path.to_str().unwrap()]).await;

        let mut settled = false;
        for _ in 0..300 {
            window.update_window_entity(&terminal, |term, window, cx| {
                term.sync(MouseInputMode::ReportToTerminal, window, cx);
            });
            let content_text = terminal.read_with(window, |term, _| term.get_content());
            if content_text.contains("LINE_39") {
                settled = true;
                break;
            }
            window
                .background_executor
                .timer(Duration::from_millis(10))
                .await;
        }
        assert!(settled, "output did not settle in time");

        // the marker was printed first, so it has scrolled out of the small viewport.
        let viewport_lines = terminal.read_with(window, |term, _| term.viewport_lines());
        let matches = window
            .update_window_entity(&terminal, |term, _, cx| {
                let searcher = Search::new("FIND_ME_MARKER").unwrap();
                term.find_matches(searcher, cx)
            })
            .await;
        assert_eq!(matches.len(), 1, "expected exactly one match");

        window.update_window_entity(&terminal, |term, window, cx| {
            term.matches = matches;
            term.activate_match(0);
            term.sync(MouseInputMode::ReportToTerminal, window, cx);
        });
        window
            .background_executor
            .timer(Duration::from_millis(50))
            .await;
        window.update_window_entity(&terminal, |term, window, cx| {
            term.sync(MouseInputMode::ReportToTerminal, window, cx);
        });

        let (selection, display_offset) = terminal.read_with(window, |term, _| {
            (
                term.last_content.selection,
                term.last_content.display_offset,
            )
        });
        let selection = selection.expect("activating a match should set a selection");
        let rendered_row = selection.start.line + display_offset as i32;
        assert!(
            (0..viewport_lines as i32).contains(&rendered_row),
            "match selection should scroll into the visible viewport (0..{viewport_lines}), \
             but its rendered row is {rendered_row} (selection line {}, display_offset {display_offset}); \
             this means the match's coordinate space and the currently-rendered content's \
             scroll position disagree",
            selection.start.line
        );

        // the prompt cursor lies far below the match and must be hidden. Without the scroll,
        // its stale row can still look plausible.
        let cursor = terminal.read_with(window, |term, _| term.last_content.cursor);
        assert_eq!(
            cursor.shape,
            CursorShape::Hidden,
            "cursor should be hidden after scrolling away to a match far from the real cursor \
             position, not rendered at a stale row (rendered row would be {}); a visible stale \
             cursor here is what showed up as a leftover cursor background in the last row",
            cursor.point.line + display_offset as i32
        );
    }

    // images must move exactly as far as the viewport scrolls and stay directly below the text
    // printed before them.
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[gpui::test]
    async fn test_image_viewport_row_tracks_repeated_line_scrolling(cx: &mut TestAppContext) {
        cx.executor().allow_parking();

        let image: &[u8] = b"\x1b_Ga=T,f=100,c=10,r=4,q=1;iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR4nGP4z8DwHwAFAAH/iZk9HQAAAABJRU5ErkJggg==\x1b\\";
        let mut payload = Vec::new();
        for i in 0..5 {
            payload.extend_from_slice(format!("BEFORE_{i}\r\n").as_bytes());
        }
        payload.extend_from_slice(image);
        payload.extend_from_slice(b"\r\n");
        for i in 0..20 {
            payload.extend_from_slice(format!("MIDDLE_{i}\r\n").as_bytes());
        }
        payload.extend_from_slice(image);
        payload.extend_from_slice(b"\r\n");
        for i in 0..20 {
            payload.extend_from_slice(format!("AFTER_{i}\r\n").as_bytes());
        }
        let path = std::env::temp_dir().join("zed_kitty_scroll_drift_payload.bin");
        std::fs::write(&path, &payload).unwrap();

        let window = cx.add_empty_window();
        let terminal =
            build_test_terminal_in_window(window, "cat", &[path.to_str().unwrap()]).await;

        // a small viewport creates plenty of scrollback.
        let bounds = TerminalBounds::new(
            px(20.),
            px(10.),
            gpui::Bounds {
                origin: gpui::Point::default(),
                size: gpui::Size {
                    width: px(200.),
                    height: px(200.), // 10 rows
                },
            },
        );
        window.update_window_entity(&terminal, |term, _, _| {
            term.ghostty
                .as_ref()
                .map(|ghostty| ghostty.lock().resize(bounds))
        });

        let mut settled = false;
        for _ in 0..300 {
            window.update_window_entity(&terminal, |term, window, cx| {
                term.sync(MouseInputMode::ReportToTerminal, window, cx);
            });
            let content_text = terminal.read_with(window, |term, _| term.get_content());
            if content_text.contains("AFTER_19") {
                settled = true;
                break;
            }
            window
                .background_executor
                .timer(Duration::from_millis(10))
                .await;
        }
        assert!(settled, "output did not settle in time");

        // scroll up one line at a time, past the top of scrollback.
        let mut baseline: collections::HashMap<u32, (i32, usize)> = collections::HashMap::default();
        for step in 1..=50 {
            let (images, display_offset, row_of_line) =
                window.update_window_entity(&terminal, |term, window, cx| {
                    term.scroll_line_up();
                    term.sync(MouseInputMode::ReportToTerminal, window, cx);
                    let content = &term.last_content;
                    let mut row_of_line = collections::HashMap::default();
                    for (line, cells) in &content.cells.iter().chunk_by(|cell| cell.point.line) {
                        let text: String = cells.map(|cell| cell.character()).collect();
                        let viewport_row = line + content.display_offset as i32;
                        row_of_line.insert(text.trim().to_string(), viewport_row);
                    }
                    (content.images.clone(), content.display_offset, row_of_line)
                });

            for placement in &images {
                let (baseline_row, baseline_offset) = *baseline
                    .entry(placement.image_id)
                    .or_insert((placement.viewport_row, display_offset));
                let scrolled = display_offset as i32 - baseline_offset as i32;
                assert_eq!(
                    placement.viewport_row,
                    baseline_row + scrolled,
                    "image {} moved differently than the viewport at step {step}",
                    placement.image_id
                );

                let line_above_row = ["BEFORE_4", "MIDDLE_19"]
                    .iter()
                    .filter_map(|line| row_of_line.get(*line).copied())
                    .filter(|row| *row < placement.viewport_row)
                    .max();
                if let Some(row) = line_above_row {
                    assert_eq!(
                        row,
                        placement.viewport_row - 1,
                        "image {} is not directly below its preceding text at step {step}",
                        placement.image_id
                    );
                }
            }
        }
        assert_eq!(
            baseline.len(),
            2,
            "both images should have scrolled into view"
        );
    }

    // resizing must not move a placed image or the drawn cursor.
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[gpui::test]
    async fn test_image_and_cursor_stable_across_resize(cx: &mut TestAppContext) {
        cx.executor().allow_parking();

        let image: &[u8] = b"\x1b_Ga=T,f=100,c=10,r=4,q=1;iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR4nGP4z8DwHwAFAAH/iZk9HQAAAABJRU5ErkJggg==\x1b\\";
        let mut payload = Vec::new();
        // scrollback above the image, like earlier commands leave behind.
        for i in 0..8 {
            payload.extend_from_slice(format!("BEFORE_{i}\r\n").as_bytes());
        }
        payload.extend_from_slice(image);
        payload.extend_from_slice(b"AFTER_IMAGE\r\n");
        let path = std::env::temp_dir().join("zed_kitty_resize_payload.bin");
        std::fs::write(&path, &payload).unwrap();

        let window = cx.add_empty_window();
        let terminal =
            build_test_terminal_in_window(window, "cat", &[path.to_str().unwrap()]).await;

        // large enough that the image and trailing text fit without scrolling.
        let initial_bounds = TerminalBounds::new(
            px(20.),
            px(10.),
            gpui::Bounds {
                origin: gpui::Point::default(),
                size: gpui::Size {
                    width: px(300.),  // 30 columns
                    height: px(400.), // 20 rows
                },
            },
        );
        window.update_window_entity(&terminal, |term, _, _| {
            term.ghostty
                .as_ref()
                .map(|ghostty| ghostty.lock().resize(initial_bounds))
        });

        let mut placements = Vec::new();
        for _ in 0..300 {
            window.update_window_entity(&terminal, |term, window, cx| {
                term.sync(MouseInputMode::ReportToTerminal, window, cx);
            });
            placements = terminal.read_with(window, |term, _| term.last_content.images.clone());
            if !placements.is_empty() {
                break;
            }
            window
                .background_executor
                .timer(Duration::from_millis(10))
                .await;
        }
        assert_eq!(placements.len(), 1, "image placement should appear");
        let row_before_resize = placements[0].viewport_row;

        // keep the rows but shrink the columns near the image width, forcing a reflow.
        let resized_bounds = TerminalBounds::new(
            px(20.),
            px(10.),
            gpui::Bounds {
                origin: gpui::Point::default(),
                size: gpui::Size {
                    width: px(120.),  // 12 columns
                    height: px(400.), // still 20 rows
                },
            },
        );
        window.update_window_entity(&terminal, |term, window, cx| {
            term.set_size(resized_bounds);
            term.sync(MouseInputMode::ReportToTerminal, window, cx);
        });
        window
            .background_executor
            .timer(Duration::from_millis(50))
            .await;
        window.update_window_entity(&terminal, |term, window, cx| {
            term.sync(MouseInputMode::ReportToTerminal, window, cx);
        });

        let (placements_after, cursor_after) = terminal.read_with(window, |term, _| {
            (
                term.last_content.images.clone(),
                term.last_content.cursor.point.line,
            )
        });
        assert_eq!(
            placements_after.len(),
            1,
            "image should still be placed after resize"
        );
        assert_eq!(
            placements_after[0].viewport_row, row_before_resize,
            "image jumped from row {row_before_resize} to row {} after a resize that didn't \
             change the row count",
            placements_after[0].viewport_row
        );
        assert!(
            cursor_after >= placements_after[0].viewport_row + 4, // r=4 rows tall
            "drawn cursor (row {cursor_after}) ended up on top of the image (bottom row {}) \
             after resize",
            placements_after[0].viewport_row + 4
        );
    }

    #[cfg(unix)]
    #[gpui::test]
    async fn test_foreground_process_command_tracks_path_command(cx: &mut TestAppContext) {
        cx.executor().allow_parking();

        let terminal =
            build_test_terminal_with_arguments(cx, "sleep".to_string(), vec!["1".to_string()])
                .await;

        assert_foreground_process_command_eventually(&terminal, "sleep", cx).await;

        let exit_status =
            terminal.read_with(cx, |terminal, cx| terminal.wait_for_completed_task(cx));
        assert!(
            exit_status.await.is_some(),
            "expected terminal completion after sleep exits"
        );
    }

    // TODO should be tested on Linux too, but does not work there well
    #[cfg(target_os = "macos")]
    #[gpui::test(iterations = 10)]
    async fn test_terminal_eof(cx: &mut TestAppContext) {
        init_test(cx);

        cx.executor().allow_parking();

        let (completion_tx, completion_rx) = async_channel::unbounded();
        let builder = cx
            .update(|cx| {
                TerminalBuilder::new(
                    None,
                    TerminalMode::interactive_with_completion(completion_tx),
                    task::Shell::System,
                    HashMap::default(),
                    SettingsCursorShape::default(),
                    AlternateScroll::On,
                    None,
                    vec![],
                    Duration::ZERO,
                    false,
                    0,
                    cx,
                    Vec::new(),
                    PathStyle::local(),
                )
            })
            .await
            .unwrap();
        // Build an empty command, which will result in a tty shell spawned.
        let terminal = cx.new(|cx| builder.subscribe(cx));

        let (event_tx, event_rx) = async_channel::unbounded::<Event>();
        cx.update(|cx| {
            cx.subscribe(&terminal, move |_, e, _| {
                event_tx.send_blocking(e.clone()).unwrap();
            })
        })
        .detach();
        cx.background_spawn(async move {
            assert_eq!(
                completion_rx.recv().await.unwrap(),
                Some(ExitStatus::default()),
                "EOF should result in the tty shell exiting successfully",
            );
        })
        .detach();

        let first_event = event_rx.recv().await.expect("No wakeup event received");

        terminal.update(cx, |terminal, _| {
            let success = terminal.try_keystroke(&Keystroke::parse("ctrl-d").unwrap(), false);
            assert!(success, "Should have registered ctrl-d sequence");
        });

        let mut all_events = vec![first_event];
        while let Ok(new_event) = event_rx.recv().await {
            all_events.push(new_event.clone());
            if new_event == Event::CloseTerminal {
                break;
            }
        }
        assert!(
            all_events.contains(&Event::CloseTerminal),
            "EOF command sequence should have triggered a TTY terminal exit, but got events: {all_events:?}",
        );
    }

    #[cfg(not(target_os = "windows"))]
    #[gpui::test(iterations = 10)]
    async fn test_terminal_closes_after_nonzero_exit(cx: &mut TestAppContext) {
        init_test(cx);

        cx.executor().allow_parking();

        let builder = cx
            .update(|cx| {
                TerminalBuilder::new(
                    None,
                    TerminalMode::interactive(),
                    task::Shell::System,
                    HashMap::default(),
                    SettingsCursorShape::default(),
                    AlternateScroll::On,
                    None,
                    vec![],
                    Duration::ZERO,
                    false,
                    0,
                    cx,
                    Vec::new(),
                    PathStyle::local(),
                )
            })
            .await
            .unwrap();
        let terminal = cx.new(|cx| builder.subscribe(cx));

        let (event_tx, event_rx) = async_channel::unbounded::<Event>();
        cx.update(|cx| {
            cx.subscribe(&terminal, move |_, e, _| {
                event_tx.send_blocking(e.clone()).unwrap();
            })
        })
        .detach();

        let first_event = event_rx.recv().await.expect("No wakeup event received");

        terminal.update(cx, |terminal, _| {
            terminal.input(b"false\r".to_vec());
        });
        cx.executor().timer(Duration::from_millis(500)).await;
        terminal.update(cx, |terminal, _| {
            terminal.input(b"exit\r".to_vec());
        });

        let mut all_events = vec![first_event];
        while let Ok(new_event) = event_rx.recv().await {
            all_events.push(new_event.clone());
            if new_event == Event::CloseTerminal {
                break;
            }
        }
        assert!(
            all_events.contains(&Event::CloseTerminal),
            "Shell exiting after `false && exit` should close terminal, but got events: {all_events:?}",
        );
    }

    #[gpui::test(iterations = 10)]
    async fn test_terminal_no_exit_on_spawn_failure(cx: &mut TestAppContext) {
        cx.executor().allow_parking();

        let (completion_tx, completion_rx) = async_channel::unbounded();
        let (program, args) = ShellBuilder::new(&Shell::System, false)
            .build(Some("asdasdasdasd".to_owned()), &["@@@@@".to_owned()]);
        let builder = cx
            .update(|cx| {
                TerminalBuilder::new(
                    None,
                    TerminalMode::interactive_with_completion(completion_tx),
                    task::Shell::WithArguments {
                        program,
                        args,
                        title_override: None,
                    },
                    HashMap::default(),
                    SettingsCursorShape::default(),
                    AlternateScroll::On,
                    None,
                    Vec::new(),
                    Duration::ZERO,
                    false,
                    0,
                    cx,
                    Vec::new(),
                    PathStyle::local(),
                )
            })
            .await
            .unwrap();
        let terminal = cx.new(|cx| builder.subscribe(cx));

        let all_events: Arc<Mutex<Vec<Event>>> = Arc::new(Mutex::new(Vec::new()));
        cx.update({
            let all_events = all_events.clone();
            |cx| {
                cx.subscribe(&terminal, move |_, e, _| {
                    all_events.lock().push(e.clone());
                })
            }
        })
        .detach();
        let completion_check_task = cx.background_spawn(async move {
            // The channel may be closed if the terminal is dropped before sending
            // the completion signal, which can happen with certain task scheduling orders.
            let exit_status = completion_rx.recv().await.ok().flatten();
            if let Some(exit_status) = exit_status {
                assert!(
                    !exit_status.success(),
                    "Wrong shell command should result in a failure"
                );
                #[cfg(target_os = "windows")]
                assert_eq!(exit_status.code(), Some(1));
                #[cfg(not(target_os = "windows"))]
                assert_eq!(exit_status.code(), Some(127)); // code 127 means "command not found" on Unix
            }
        });

        completion_check_task.await;
        cx.executor().timer(Duration::from_millis(500)).await;

        assert!(
            !all_events
                .lock()
                .iter()
                .any(|event| event == &Event::CloseTerminal),
            "Wrong shell command should update the title but not should not close the terminal to show the error message, but got events: {all_events:?}",
        );
    }

    #[test]
    fn test_rgb_for_index() {
        // Test every possible value in the color cube.
        for i in 16..=231 {
            let (r, g, b) = rgb_for_index(i);
            assert_eq!(i, 16 + 36 * r + 6 * g + b);
        }
    }

    #[gpui::test]
    fn test_mouse_to_cell_test(mut rng: StdRng) {
        const ITERATIONS: usize = 10;
        const PRECISION: usize = 1000;

        for _ in 0..ITERATIONS {
            let viewport_cells = rng.random_range(15..20);
            let cell_size =
                rng.random_range(5 * PRECISION..20 * PRECISION) as f32 / PRECISION as f32;

            let size = crate::TerminalBounds {
                cell_width: Pixels::from(cell_size),
                line_height: Pixels::from(cell_size),
                bounds: bounds(
                    GpuiPoint::default(),
                    size(
                        Pixels::from(cell_size * (viewport_cells as f32)),
                        Pixels::from(cell_size * (viewport_cells as f32)),
                    ),
                ),
            };

            let cells = get_cells(size, &mut rng);
            let content = convert_cells_to_content(size, &cells);

            for row in 0..(viewport_cells - 1) {
                let row = row as usize;
                for col in 0..(viewport_cells - 1) {
                    let col = col as usize;

                    let row_offset = rng.random_range(0..PRECISION) as f32 / PRECISION as f32;
                    let col_offset = rng.random_range(0..PRECISION) as f32 / PRECISION as f32;

                    let mouse_pos = point(
                        Pixels::from(col as f32 * cell_size + col_offset),
                        Pixels::from(row as f32 * cell_size + row_offset),
                    );

                    let content_index =
                        content_index_for_mouse(mouse_pos, &content.terminal_bounds);
                    let mouse_cell = content.cells[content_index].character();
                    let real_cell = cells[row][col];

                    assert_eq!(mouse_cell, real_cell);
                }
            }
        }
    }

    #[gpui::test]
    fn test_mouse_to_cell_clamp(mut rng: StdRng) {
        let size = crate::TerminalBounds {
            cell_width: Pixels::from(10.),
            line_height: Pixels::from(10.),
            bounds: bounds(
                GpuiPoint::default(),
                size(Pixels::from(100.), Pixels::from(100.)),
            ),
        };

        let cells = get_cells(size, &mut rng);
        let content = convert_cells_to_content(size, &cells);

        assert_eq!(
            content.cells[content_index_for_mouse(
                point(Pixels::from(-10.), Pixels::from(-10.)),
                &content.terminal_bounds,
            )]
            .character(),
            cells[0][0]
        );
        assert_eq!(
            content.cells[content_index_for_mouse(
                point(Pixels::from(1000.), Pixels::from(1000.)),
                &content.terminal_bounds,
            )]
            .character(),
            cells[9][9]
        );
    }

    #[gpui::test]
    async fn test_set_size_coalesces_pixel_only_changes(cx: &mut TestAppContext) {
        let builder = cx.update(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::Block,
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
        });
        let mut terminal = builder.terminal;

        let base_bounds = TerminalBounds {
            cell_width: Pixels::from(10.),
            line_height: Pixels::from(10.),
            bounds: bounds(
                GpuiPoint::default(),
                size(Pixels::from(100.), Pixels::from(100.)),
            ),
        };

        terminal.set_size(base_bounds);
        terminal.events.clear();
        assert_eq!(terminal.last_content.terminal_bounds, base_bounds);

        // Pixel-only change: height grows by 1px but still the same number of rows/cols.
        let mut pixel_changed = base_bounds;
        pixel_changed.bounds.size.height = Pixels::from(101.);
        terminal.set_size(pixel_changed);
        assert!(terminal.events.is_empty());
        assert_eq!(terminal.last_content.terminal_bounds, pixel_changed);

        // Grid change: height increases enough to add a row.
        let mut grid_changed = base_bounds;
        grid_changed.bounds.size.height = Pixels::from(110.);
        terminal.set_size(grid_changed);
        assert!(matches!(
            terminal.events.back(),
            Some(InternalEvent::Resize(_))
        ));
    }

    fn get_cells(size: TerminalBounds, rng: &mut StdRng) -> Vec<Vec<char>> {
        let mut cells = Vec::new();

        for _ in 0..size.num_lines() {
            let mut row_vec = Vec::new();
            for _ in 0..size.num_columns() {
                let cell_char = rng.sample(distr::Alphanumeric) as char;
                row_vec.push(cell_char)
            }
            cells.push(row_vec)
        }

        cells
    }

    fn convert_cells_to_content(terminal_bounds: TerminalBounds, cells: &[Vec<char>]) -> Content {
        let mut ic = Vec::new();

        for (index, row) in cells.iter().enumerate() {
            for (cell_index, cell_char) in row.iter().enumerate() {
                let mut cell = Cell::default();
                cell.set_character(*cell_char);
                ic.push(IndexedCell {
                    point: Point::new(index as i32, cell_index),
                    cell,
                });
            }
        }

        Content {
            cells: ic,
            terminal_bounds,
            ..Default::default()
        }
    }

    #[gpui::test]
    async fn test_write_init_command_after_startup_clears_without_shell_command(
        cx: &mut TestAppContext,
    ) {
        let terminal = cx.new(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
            .subscribe(cx)
        });

        terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"startup output\nprompt", cx);
        });

        let wrote = terminal.update(cx, |terminal, cx| {
            terminal.write_init_command_after_startup(b"agent\r".to_vec(), cx)
        });
        assert!(wrote);
        let content = terminal.update(cx, |terminal, _| terminal.get_content());
        assert!(
            !content.contains("startup output"),
            "startup output should be cleared internally before writing the init command"
        );
        let input_log = terminal.update(cx, |terminal, _| terminal.take_input_log());
        assert_eq!(input_log, vec![b"agent\r".to_vec()]);
    }

    #[gpui::test]
    async fn test_write_init_command_after_startup_skips_after_keyboard_input(
        cx: &mut TestAppContext,
    ) {
        let terminal = cx.new(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
            .subscribe(cx)
        });

        let wrote = terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"startup output\nprompt", cx);
            terminal.input(b"user input".to_vec());
            terminal.write_init_command_after_startup(b"agent\r".to_vec(), cx)
        });
        assert!(!wrote);
        let content = terminal.update(cx, |terminal, _| terminal.get_content());
        assert!(
            content.contains("startup output"),
            "startup output should be left alone when the init command is skipped"
        );
        let input_log = terminal.update(cx, |terminal, _| terminal.take_input_log());
        assert_eq!(input_log, vec![b"user input".to_vec()]);
    }

    #[gpui::test]
    async fn test_write_init_command_after_startup_skips_after_child_exit(cx: &mut TestAppContext) {
        let terminal = cx.new(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
            .subscribe(cx)
        });

        terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"shell failed to start\nprompt", cx);
            #[cfg(unix)]
            let exit_status =
                <ExitStatus as std::os::unix::process::ExitStatusExt>::from_raw(1 << 8);
            #[cfg(windows)]
            let exit_status = <ExitStatus as std::os::windows::process::ExitStatusExt>::from_raw(1);
            terminal.register_task_finished(Some(exit_status), cx);
        });

        let wrote = terminal.update(cx, |terminal, cx| {
            terminal.write_init_command_after_startup(b"agent\r".to_vec(), cx)
        });
        assert!(!wrote);
        let content = terminal.update(cx, |terminal, _| terminal.get_content());
        assert!(
            content.contains("shell failed to start"),
            "startup failure output should be preserved when the init command is skipped"
        );
        let input_log = terminal.update(cx, |terminal, _| terminal.take_input_log());
        assert!(
            input_log.is_empty(),
            "init command should not be written after the child has exited, got {input_log:?}"
        );
    }

    #[gpui::test]
    async fn exit_guard_is_dropped_when_the_child_exits(cx: &mut TestAppContext) {
        let terminal = cx.new(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
            .subscribe(cx)
        });
        let guard = Arc::new(());
        terminal.update(cx, |terminal, _| {
            terminal.hold_until_exit(Box::new(guard.clone()))
        });
        assert_eq!(Arc::strong_count(&guard), 2);
        terminal.update(cx, |terminal, cx| terminal.register_task_finished(None, cx));
        assert_eq!(Arc::strong_count(&guard), 1);
    }

    #[gpui::test]
    async fn test_write_output_converts_lf_to_crlf(cx: &mut TestAppContext) {
        let terminal = cx.new(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
            .subscribe(cx)
        });

        // Test simple LF conversion
        terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"line1\nline2\n", cx);
        });

        // Get the content by directly accessing the term
        let content = terminal.update(cx, |terminal, cx| {
            terminal.refresh_last_content_from_ghostty(cx);
            terminal.last_content.clone()
        });

        // If LF is properly converted to CRLF, each line should start at column 0
        // The diagonal staircase bug would cause increasing column positions

        // Get the cells and check that lines start at column 0
        let cells = &content.cells;
        let mut line1_col0 = false;
        let mut line2_col0 = false;

        for cell in cells {
            if cell.character() == 'l' && cell.point.column == 0 {
                if cell.point.line == 0 && !line1_col0 {
                    line1_col0 = true;
                } else if cell.point.line == 1 && !line2_col0 {
                    line2_col0 = true;
                }
            }
        }

        assert!(line1_col0, "First line should start at column 0");
        assert!(line2_col0, "Second line should start at column 0");
    }

    #[gpui::test]
    async fn test_write_output_preserves_existing_crlf(cx: &mut TestAppContext) {
        let terminal = cx.new(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
            .subscribe(cx)
        });

        // Test that existing CRLF doesn't get doubled
        terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"line1\r\nline2\r\n", cx);
        });

        // Get the content by directly accessing the term
        let content = terminal.update(cx, |terminal, cx| {
            terminal.refresh_last_content_from_ghostty(cx);
            terminal.last_content.clone()
        });

        let cells = &content.cells;

        // Check that both lines start at column 0
        let mut found_lines_at_column_0 = 0;
        for cell in cells {
            if cell.character() == 'l' && cell.point.column == 0 {
                found_lines_at_column_0 += 1;
            }
        }

        assert!(
            found_lines_at_column_0 >= 2,
            "Both lines should start at column 0"
        );
    }

    #[gpui::test]
    async fn test_write_output_preserves_bare_cr(cx: &mut TestAppContext) {
        let terminal = cx.new(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
            .subscribe(cx)
        });

        // Test that bare CR (without LF) is preserved
        terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"hello\rworld", cx);
        });

        // Get the content by directly accessing the term
        let content = terminal.update(cx, |terminal, cx| {
            terminal.refresh_last_content_from_ghostty(cx);
            terminal.last_content.clone()
        });

        let cells = &content.cells;

        // Check that we have "world" at the beginning of the line
        let mut text = String::new();
        for cell in cells.iter().take(5) {
            if cell.point.line == 0 {
                text.push(cell.character());
            }
        }

        assert!(
            text.starts_with("world"),
            "Bare CR should allow overwriting: got '{}'",
            text
        );
    }

    fn display_only_terminal(cx: &mut TestAppContext) -> Entity<Terminal> {
        cx.new(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
            .subscribe(cx)
        })
    }

    fn terminal_content(terminal: &Entity<Terminal>, cx: &mut TestAppContext) -> Content {
        terminal.update(cx, |terminal, cx| {
            terminal.refresh_last_content_from_ghostty(cx);
            terminal.last_content.clone()
        })
    }

    fn written_content(chunks: &[&[u8]], cx: &mut TestAppContext) -> Content {
        let terminal = display_only_terminal(cx);
        for chunk in chunks {
            terminal.update(cx, |terminal, cx| terminal.write_output(chunk, cx));
        }
        terminal_content(&terminal, cx)
    }

    #[gpui::test]
    async fn test_replace_display_output_rebuilds_screen_and_accepts_appends(
        cx: &mut TestAppContext,
    ) {
        let bounds = TerminalBounds::new(
            px(20.),
            px(10.),
            bounds(point(px(0.), px(0.)), size(px(300.), px(160.))),
        );
        let terminal = cx.new(|cx| {
            TerminalBuilder::new_display_only_with_bounds(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
                bounds,
            )
            .subscribe(cx)
        });
        let entity_id = terminal.entity_id();
        terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"old history\r\n\x1b[?1049h\x1b[Hold alternate", cx);
            terminal
                .ghostty
                .as_ref()
                .expect("display-only terminal")
                .lock()
                .set_selection(Some(SelectionRange {
                    start: Point::new(0, 0),
                    end: Point::new(0, 2),
                    is_block: false,
                }))
                .expect("select");
            terminal.refresh_last_content_from_ghostty(cx);
            assert_eq!(terminal.selection_text(), Some("old"));
            terminal.events.push_back(InternalEvent::Copy(None));
            terminal
                .events
                .push_back(InternalEvent::ScrollToPoint(Point::new(0, 0)));
            terminal
                .matches
                .push(Range::new(Point::new(0, 0), Point::new(0, 3)));
            terminal
                .replace_display_output(b"new", cx)
                .expect("replace");
            terminal.write_output(b" content", cx);
        });
        terminal.read_with(cx, |terminal, _| {
            assert_eq!(terminal.get_content().trim(), "new content");
            assert_eq!(terminal.last_content.terminal_bounds, bounds);
            assert_eq!(terminal.viewport_lines(), bounds.num_lines());
            assert!(terminal.matches.is_empty());
            assert!(terminal.selection_text().is_none());
            assert!(terminal.events.is_empty());
            assert!(
                !terminal
                    .ghostty
                    .as_ref()
                    .expect("display-only terminal")
                    .lock()
                    .modes()
                    .expect("modes")
                    .contains(Modes::ALT_SCREEN)
            );
        });
        assert_eq!(terminal.entity_id(), entity_id);
    }

    #[gpui::test]
    async fn test_selection_text_is_built_on_demand(cx: &mut TestAppContext) {
        let (terminal, cx) = init_terminal_test_with_window(cx, b"one two");
        terminal.update_in(cx, |terminal, window, cx| {
            assert_eq!(terminal.selection_text(), None);
            let range = Range::new(Point::new(0, 0), Point::new(0, 2));
            terminal.set_selection(Some(Selection::simple_range(range)));
            terminal.sync(MouseInputMode::ReportToTerminal, window, cx);
            assert!(terminal.last_content.selection_text.get().is_none());
            terminal.write_output(b"\rten", cx);
            assert_eq!(terminal.selection_text(), Some("ten"));
            terminal.write_output(b"\rsix", cx);
            assert_eq!(terminal.selection_text(), Some("ten"));
            terminal.sync(MouseInputMode::ReportToTerminal, window, cx);
            assert_eq!(terminal.selection_text(), Some("six"));
        });
    }

    #[gpui::test]
    async fn test_replace_display_output_discards_superseded_resizes(cx: &mut TestAppContext) {
        let (terminal, cx) = init_terminal_test_with_window(cx, b"");
        terminal.update_in(cx, |terminal, window, cx| {
            let wide = TerminalBounds::new(
                px(20.),
                px(10.),
                bounds(point(px(0.), px(0.)), size(px(400.), px(160.))),
            );
            let narrow = TerminalBounds::new(
                px(20.),
                px(10.),
                bounds(point(px(0.), px(0.)), size(px(50.), px(160.))),
            );
            terminal.set_size(wide);
            terminal.sync(MouseInputMode::ReportToTerminal, window, cx);
            terminal.set_size(narrow);
            terminal.scroll_up_by(1);
            terminal.set_size(wide);
            terminal
                .replace_display_output(b"\x1b[?1049habcdefghijklmnop", cx)
                .expect("snapshot at latest dimensions");
            assert_eq!(terminal.get_content().trim(), "abcdefghijklmnop");
            terminal.sync(MouseInputMode::ReportToTerminal, window, cx);
            assert_eq!(terminal.get_content().trim(), "abcdefghijklmnop");
            assert_eq!(terminal.last_content.terminal_bounds, wide);
        });
    }

    #[gpui::test]
    async fn test_replace_display_output_resets_parser_and_queued_title(cx: &mut TestAppContext) {
        let terminal = display_only_terminal(cx);
        terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"\x1b]0;stale\x07\x1b[", cx);
            terminal
                .replace_display_output(b"fresh", cx)
                .expect("replace");
            terminal.write_output(b"!", cx);
        });
        cx.run_until_parked();
        terminal.read_with(cx, |terminal, _| {
            assert_eq!(terminal.get_content().trim(), "fresh!");
            assert!(terminal.breadcrumb_text.is_empty());
        });
        terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"\xc3", cx);
            terminal.replace_display_output(b"", cx).expect("clear");
            terminal.write_output(b"\x1b]0;current\x07ok", cx);
        });
        cx.run_until_parked();
        terminal.read_with(cx, |terminal, _| {
            assert_eq!(terminal.get_content().trim(), "ok");
            assert_eq!(terminal.breadcrumb_text, "current");
        });
    }

    #[gpui::test]
    async fn test_write_output_is_independent_of_chunk_boundaries(cx: &mut TestAppContext) {
        let bytes = b"A\nB\rC\r\n\x1b[31mR\xc3\xa9\x1b[0m\x1b[2;6HX";
        let whole = written_content(&[bytes], cx);
        let cells = |content: &Content| {
            content
                .cells
                .iter()
                .map(|cell| (cell.point, cell.cell.clone()))
                .collect::<Vec<_>>()
        };
        let whole_cells = cells(&whole);
        let whole_cursor = whole.cursor.point;

        let red_r = whole
            .cells
            .iter()
            .find(|cell| cell.character() == 'R')
            .expect("output should contain the styled R");
        assert_eq!(red_r.point, Point::new(2, 0));
        let accented = whole
            .cells
            .iter()
            .find(|cell| cell.character() == '\u{e9}')
            .expect("output should contain the complete UTF-8 character");
        assert_eq!(accented.point, Point::new(2, 1));
        assert_eq!(accented.foreground(), red_r.foreground());
        let positioned = whole
            .cells
            .iter()
            .find(|cell| cell.point == Point::new(1, 5))
            .expect("cursor movement should position X");
        assert_eq!(positioned.character(), 'X');
        assert_ne!(positioned.foreground(), red_r.foreground());
        assert_eq!(whole_cursor, Point::new(1, 6));

        for split in 0..=bytes.len() {
            let (first, second) = bytes.split_at(split);
            let split_content = written_content(&[b"", first, b"", second, b""], cx);
            assert_eq!(
                cells(&split_content),
                whole_cells,
                "two-part split at byte {split}"
            );
            assert_eq!(
                split_content.cursor.point, whole_cursor,
                "two-part cursor at byte {split}"
            );
        }

        let byte_chunks = bytes
            .iter()
            .map(std::slice::from_ref)
            .chain(std::iter::once(&[][..]))
            .collect::<Vec<_>>();
        let bytewise = written_content(&byte_chunks, cx);
        assert_eq!(cells(&bytewise), whole_cells);
        assert_eq!(bytewise.cursor.point, whole_cursor);
    }

    #[gpui::test]
    async fn test_display_only_write_output_ignores_osc52(cx: &mut TestAppContext) {
        cx.update(|cx| {
            let settings_store = settings::SettingsStore::test(cx);
            cx.set_global(settings_store);
            cx.write_to_clipboard(ClipboardItem::new_string("original".to_string()));
        });

        let terminal = cx.new(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
            .subscribe(cx)
        });

        terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"\x1b]52;c;b3ZlcndyaXR0ZW4=\x07", cx);
        });
        cx.run_until_parked();

        let clipboard_text = cx.update(|cx| cx.read_from_clipboard().and_then(|item| item.text()));
        assert_eq!(clipboard_text.as_deref(), Some("original"));
    }

    #[gpui::test]
    async fn test_synchronized_output_holds_back_rendering(cx: &mut TestAppContext) {
        let terminal = cx.new(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
            .subscribe(cx)
        });
        let rendered_text = |cx: &mut TestAppContext| {
            terminal.update(cx, |terminal, cx| {
                terminal.refresh_last_content_from_ghostty(cx);
                terminal
                    .last_content
                    .cells
                    .iter()
                    .map(|cell| cell.character())
                    .collect::<String>()
            })
        };

        terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"\x1b[?2026hfirst", cx);
        });
        assert!(!rendered_text(cx).contains("first"));

        terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"\x1b[?2026l", cx);
        });
        assert!(rendered_text(cx).contains("first"));

        // a program that never ends its update is rendered once the timeout expires.
        terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"\x1b[?2026hsecond", cx);
        });
        assert!(!rendered_text(cx).contains("second"));
        cx.executor()
            .advance_clock(ghostty::SYNCHRONIZED_OUTPUT_TIMEOUT);
        cx.run_until_parked();
        assert!(rendered_text(cx).contains("second"));
    }

    #[gpui::test]
    async fn test_progress_reports_show_until_removed_or_stale(cx: &mut TestAppContext) {
        let terminal = cx.new(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                Some(10_000),
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
            .subscribe(cx)
        });
        let progress =
            |cx: &mut TestAppContext| terminal.read_with(cx, |terminal, _| terminal.progress());

        terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"\x1b]9;4;1;30\x07", cx)
        });
        assert_eq!(progress(cx), Some(TerminalProgress::Normal(30)));
        terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"\x1b]9;4;0\x07", cx)
        });
        assert_eq!(progress(cx), None);

        terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"\x1b]9;4;3\x07", cx)
        });
        cx.executor().advance_clock(PROGRESS_TIMEOUT / 2);
        cx.run_until_parked();
        assert_eq!(progress(cx), Some(TerminalProgress::Indeterminate));
        cx.executor().advance_clock(PROGRESS_TIMEOUT);
        cx.run_until_parked();
        assert_eq!(
            progress(cx),
            None,
            "a program that stopped reporting should not keep it"
        );
    }

    #[gpui::test]
    async fn test_scrollback_is_compressed_once_output_goes_idle(cx: &mut TestAppContext) {
        let terminal = cx.new(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                Some(10_000),
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
            .subscribe(cx)
        });
        let compression_steps = |cx: &mut TestAppContext| {
            terminal.read_with(cx, |terminal, _| {
                terminal
                    .ghostty
                    .as_ref()
                    .map_or(0, |ghostty| ghostty.lock().idle_compression_steps)
            })
        };

        for batch in 0..2 {
            let output = (0..2_000)
                .map(|line| format!("batch {batch} line {line}\n"))
                .collect::<String>();
            terminal.update(cx, |terminal, cx| {
                terminal.write_output(output.as_bytes(), cx)
            });
            cx.executor()
                .advance_clock(ghostty::IDLE_COMPRESSION_DELAY / 2);
            cx.run_until_parked();
            assert_eq!(compression_steps(cx), 0, "output was still arriving");
        }

        cx.executor().advance_clock(ghostty::IDLE_COMPRESSION_DELAY);
        cx.run_until_parked();
        assert!(compression_steps(cx) > 0);
    }

    // clipboard writes must also work through the PTY parser thread.
    #[gpui::test]
    async fn test_osc52_clipboard_write_via_real_pty(cx: &mut TestAppContext) {
        cx.executor().allow_parking();

        cx.update(|cx| {
            cx.write_to_clipboard(ClipboardItem::new_string("original".to_string()));
        });

        // `hello from ghostty` in base64.
        let escape: &[u8] = b"\x1b]52;c;aGVsbG8gZnJvbSBnaG9zdHR5\x07";
        let path = std::env::temp_dir().join("zed_osc52_test_payload.bin");
        std::fs::write(&path, escape).unwrap();

        let _terminal = build_test_terminal(cx, "cat", &[path.to_str().unwrap()]).await;

        let mut clipboard_text = None;
        for _ in 0..300 {
            clipboard_text = cx.update(|cx| cx.read_from_clipboard().and_then(|item| item.text()));
            if clipboard_text.as_deref() == Some("hello from ghostty") {
                break;
            }
            cx.background_executor
                .timer(Duration::from_millis(10))
                .await;
        }

        assert_eq!(clipboard_text.as_deref(), Some("hello from ghostty"));
    }

    // Ghostty answers OSC 11 queries after an override, so Zed must not answer as well.
    #[gpui::test]
    async fn test_osc11_color_query_answers_from_ghostty_override(cx: &mut TestAppContext) {
        let terminal = cx.new(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
            .subscribe(cx)
        });

        terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"\x1b]11;rgb:12/34/56\x07", cx);
        });
        cx.run_until_parked();

        terminal.update(cx, |terminal, cx| {
            terminal.take_pty_write_log();
            terminal.write_output(b"\x1b]11;?\x07", cx);
        });
        cx.run_until_parked();

        let pty_writes = terminal.update(cx, |terminal, _| terminal.take_pty_write_log());
        let responses: Vec<String> = pty_writes
            .iter()
            .map(|bytes| String::from_utf8_lossy(bytes).into_owned())
            .collect();
        assert_eq!(
            pty_writes.len(),
            1,
            "expected exactly one OSC 11 response, got {responses:?}"
        );
        assert!(
            responses[0].contains("rgb:1212/3434/5656"),
            "expected the OSC 11 SET override to be echoed back, got {responses:?}"
        );
    }

    // the theme default is configured at construction, so a query gets exactly one answer.
    #[gpui::test]
    async fn test_osc11_color_query_answers_from_synced_theme_default(cx: &mut TestAppContext) {
        init_test(cx);

        let terminal = cx.new(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
            .subscribe(cx)
        });

        let expected_background =
            cx.update(|cx| to_vte_rgb(get_color_at_index(257, cx.theme().as_ref())));

        terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"\x1b]11;?\x07", cx);
        });
        cx.run_until_parked();

        let pty_writes = terminal.update(cx, |terminal, _| terminal.take_pty_write_log());
        let responses: Vec<String> = pty_writes
            .iter()
            .map(|bytes| String::from_utf8_lossy(bytes).into_owned())
            .collect();
        assert_eq!(
            pty_writes.len(),
            1,
            "expected exactly one OSC 11 response (the synced theme default), got {responses:?}"
        );
        let expected = format!(
            "rgb:{0:02x}{0:02x}/{1:02x}{1:02x}/{2:02x}{2:02x}",
            expected_background.r, expected_background.g, expected_background.b
        );
        assert!(
            responses[0].contains(&expected),
            "expected the synced theme background {expected:?} to be echoed back, got {responses:?}"
        );
    }

    // Ghostty always answers palette queries, so Zed must never answer them too.
    #[gpui::test]
    async fn test_osc4_palette_query_answered_once_by_ghostty(cx: &mut TestAppContext) {
        let terminal = cx.new(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::default(),
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
            .subscribe(cx)
        });

        terminal.update(cx, |terminal, cx| {
            terminal.write_output(b"\x1b]4;1;?\x07", cx);
        });
        cx.run_until_parked();

        let pty_writes = terminal.update(cx, |terminal, _| terminal.take_pty_write_log());
        let responses: Vec<String> = pty_writes
            .iter()
            .map(|bytes| String::from_utf8_lossy(bytes).into_owned())
            .collect();
        assert_eq!(
            pty_writes.len(),
            1,
            "expected exactly one OSC 4 response, got {responses:?}"
        );
        assert!(
            responses[0].starts_with("\x1b]4;1;rgb:"),
            "expected a well-formed OSC 4 response, got {responses:?}"
        );
    }

    mod hyperlinks {
        use super::{
            init_terminal_test, init_terminal_test_with_window, left_mouse_down_at,
            left_mouse_up_at,
        };
        use crate::*;
        use gpui::{
            BorrowAppContext as _, Context, Entity, Modifiers, MouseButton, MouseDownEvent,
            MouseMoveEvent, MouseUpEvent, Pixels, Subscription, TestAppContext, VisualContext,
            VisualTestContext, point,
        };
        use std::ops::RangeInclusive;
        use util::default;

        fn ctrl_mouse_down_at(
            terminal: &mut Terminal,
            position: GpuiPoint<Pixels>,
            cx: &mut Context<Terminal>,
        ) {
            let mouse_down = MouseDownEvent {
                button: MouseButton::Left,
                position,
                modifiers: Modifiers::secondary_key(cx),
                click_count: 1,
                first_mouse: true,
            };
            terminal.mouse_down(&mouse_down, MouseInputMode::ReportToTerminal, cx);
        }

        fn ctrl_mouse_drag_to(
            terminal: &mut Terminal,
            position: GpuiPoint<Pixels>,
            cx: &mut Context<Terminal>,
        ) {
            let terminal_bounds = terminal.last_content.terminal_bounds.bounds;
            let drag_event = MouseMoveEvent {
                position,
                pressed_button: Some(MouseButton::Left),
                modifiers: Modifiers::secondary_key(cx),
            };
            terminal.mouse_drag(
                &drag_event,
                terminal_bounds,
                MouseInputMode::ReportToTerminal,
                cx,
            );
        }

        fn ctrl_mouse_up_at(
            terminal: &mut Terminal,
            position: GpuiPoint<Pixels>,
            cx: &mut Context<Terminal>,
        ) {
            let mouse_up = MouseUpEvent {
                button: MouseButton::Left,
                position,
                modifiers: Modifiers::secondary_key(cx),
                click_count: 1,
            };
            terminal.mouse_up(&mouse_up, MouseInputMode::ReportToTerminal, cx);
        }

        macro_rules! any_event_matches {
            ($terminal:ident, $event:pat) => {
                $terminal.events.iter().any(|event| matches!(event, $event))
            };
        }

        #[gpui::test]
        async fn test_ctrl_click_same_position(cx: &mut TestAppContext) {
            let terminal = init_terminal_test(cx, b"Visit https://zed.dev/ for more\r\n");

            terminal.update(cx, |terminal, cx| {
                let click_position = point(px(80.0), px(10.0));
                ctrl_mouse_down_at(terminal, click_position, cx);
                ctrl_mouse_up_at(terminal, click_position, cx);

                assert!(
                    any_event_matches!(terminal, InternalEvent::ProcessHyperlink(_, true)),
                    "Should have ProcessHyperlink event when ctrl+clicking on same hyperlink position"
                );
            });
        }

        #[gpui::test]
        async fn test_hyperlink_ctrl_click_same_position_in_mouse_mode(cx: &mut TestAppContext) {
            let terminal = init_terminal_test(cx, b"Visit https://zed.dev/ for more\r\n");

            terminal.update(cx, |terminal, cx| {
            terminal.last_content.mode = Modes::MOUSE_MODE;

            let click_position = point(px(80.0), px(10.0));
            ctrl_mouse_down_at(terminal, click_position, cx);
            ctrl_mouse_up_at(terminal, click_position, cx);

            assert!(
                any_event_matches!(terminal, InternalEvent::ProcessHyperlink(_, true)),
                "Should have ProcessHyperlink event when ctrl+clicking on same hyperlink position in mouse mode"
            );
            assert!(
                terminal.take_pty_write_log().is_empty(),
                "a consumed link click must not be reported to the PTY"
            );
        });
        }

        #[gpui::test]
        async fn test_local_selection_activates_hyperlink_in_mouse_mode(cx: &mut TestAppContext) {
            let terminal = init_terminal_test(cx, b"Visit https://zed.dev/ for more\r\n");

            terminal.update(cx, |terminal, cx| {
                terminal.last_content.mode = Modes::MOUSE_MODE;
                let position = point(px(80.0), px(10.0));
                let mouse_down = MouseDownEvent {
                    button: MouseButton::Left,
                    position,
                    modifiers: Modifiers::secondary_key(cx),
                    click_count: 1,
                    first_mouse: true,
                };
                let mouse_up = MouseUpEvent {
                    button: MouseButton::Left,
                    position,
                    modifiers: Modifiers::secondary_key(cx),
                    click_count: 1,
                };

                terminal.mouse_down(&mouse_down, MouseInputMode::LocalSelection, cx);
                terminal.mouse_up(&mouse_up, MouseInputMode::LocalSelection, cx);

                assert!(any_event_matches!(
                    terminal,
                    InternalEvent::ProcessHyperlink(_, true)
                ));
                assert!(terminal.take_pty_write_log().is_empty());
            });
        }

        #[gpui::test]
        async fn test_hyperlink_ctrl_click_mismatch_in_mouse_mode_consumes_gesture(
            cx: &mut TestAppContext,
        ) {
            let terminal = init_terminal_test(
                cx,
                b"Visit https://zed.dev/ for more\r\nThis is another line\r\n",
            );

            terminal.update(cx, |terminal, cx| {
            terminal.last_content.mode = Modes::MOUSE_MODE;
            terminal.take_pty_write_log();

            let down_position = point(px(80.0), px(10.0));
            let up_position = point(px(10.0), px(30.0));

            ctrl_mouse_down_at(terminal, down_position, cx);
            terminal.mouse_move(
                &MouseMoveEvent {
                    position: up_position,
                    pressed_button: Some(MouseButton::Left),
                    modifiers: Modifiers::secondary_key(cx),
                },
                MouseInputMode::ReportToTerminal,
                cx,
            );
            ctrl_mouse_up_at(terminal, up_position, cx);

            assert!(
                !any_event_matches!(terminal, InternalEvent::ProcessHyperlink(_, _)),
                "Should NOT open a link when press and release land on different hyperlinks"
            );
            let pty_writes = terminal.take_pty_write_log();
            assert!(
                pty_writes.is_empty(),
                "a captured press must consume the whole gesture, but reports leaked to the PTY: {pty_writes:?}"
            );
        });
        }

        #[gpui::test]
        async fn test_plain_click_on_hyperlink_in_mouse_mode_is_reported(cx: &mut TestAppContext) {
            let terminal = init_terminal_test(cx, b"Visit https://zed.dev/ for more\r\n");

            terminal.update(cx, |terminal, cx| {
                terminal.last_content.mode = Modes::MOUSE_MODE;
                terminal.take_pty_write_log();

                let click_position = point(px(80.0), px(10.0));
                left_mouse_down_at(terminal, click_position, cx);
                left_mouse_up_at(terminal, click_position, cx);

                assert!(
                    !any_event_matches!(terminal, InternalEvent::ProcessHyperlink(_, _)),
                    "a plain click must not open a link"
                );
                let pty_writes = terminal.take_pty_write_log();
                assert_eq!(
                    pty_writes.len(),
                    2,
                    "expected press and release reports, got {pty_writes:?}"
                );
            });
        }

        #[gpui::test]
        async fn test_ctrl_click_on_non_hyperlink_in_mouse_mode_is_reported(
            cx: &mut TestAppContext,
        ) {
            let terminal = init_terminal_test(cx, b"Visit https://zed.dev/ for more\r\n");

            terminal.update(cx, |terminal, cx| {
                terminal.last_content.mode = Modes::MOUSE_MODE;
                terminal.take_pty_write_log();

                // Past the end of the line: nothing link-like under the cursor.
                let click_position = point(px(370.0), px(10.0));
                ctrl_mouse_down_at(terminal, click_position, cx);
                ctrl_mouse_up_at(terminal, click_position, cx);

                assert!(
                    !any_event_matches!(terminal, InternalEvent::ProcessHyperlink(_, _)),
                    "a secondary click off a link must not open anything"
                );
                let pty_writes = terminal.take_pty_write_log();
                assert_eq!(
                    pty_writes.len(),
                    2,
                    "expected press and release reports, got {pty_writes:?}"
                );
            });
        }

        #[gpui::test]
        async fn test_ctrl_click_in_mouse_mode_forwards_when_setting_disabled(
            cx: &mut TestAppContext,
        ) {
            let terminal = init_terminal_test(cx, b"Visit https://zed.dev/ for more\r\n");

            cx.update_global(|store: &mut settings::SettingsStore, cx| {
                store.update_user_settings(cx, |settings| {
                    settings
                        .terminal
                        .get_or_insert_default()
                        .open_links_in_mouse_mode = Some(false);
                });
            });

            terminal.update(cx, |terminal, cx| {
                terminal.last_content.mode = Modes::MOUSE_MODE;

                let click_position = point(px(80.0), px(10.0));
                ctrl_mouse_down_at(terminal, click_position, cx);
                ctrl_mouse_up_at(terminal, click_position, cx);

                assert!(
                    !any_event_matches!(terminal, InternalEvent::ProcessHyperlink(_, _)),
                    "with the setting disabled, ctrl+click must not open links in mouse mode"
                );
                let pty_writes = terminal.take_pty_write_log();
                assert_eq!(
                    pty_writes.len(),
                    2,
                    "expected press and release reports, got {pty_writes:?}"
                );
            });
        }

        #[gpui::test]
        async fn test_hyperlink_ctrl_click_drag_outside_bounds(cx: &mut TestAppContext) {
            let terminal = init_terminal_test(
                cx,
                b"Visit https://zed.dev/ for more\r\nThis is another line\r\n",
            );

            terminal.update(cx, |terminal, cx| {
                let down_position = point(px(80.0), px(10.0));
                let up_position = point(px(10.0), px(50.0));

                ctrl_mouse_down_at(terminal, down_position, cx);
                ctrl_mouse_drag_to(terminal, up_position, cx);
                ctrl_mouse_up_at(terminal, up_position, cx);

                assert!(
                    !any_event_matches!(terminal, InternalEvent::ProcessHyperlink(_, _)),
                    "Should NOT have ProcessHyperlink event when dragging outside the hyperlink"
                );
            });
        }

        #[gpui::test]
        async fn test_ctrl_click_drag_within_bounds(cx: &mut TestAppContext) {
            let terminal = init_terminal_test(cx, b"Visit https://zed.dev/ for more\r\n");

            terminal.update(cx, |terminal, cx| {
                let down_position = point(px(70.0), px(10.0));
                let up_position = point(px(130.0), px(10.0));

                ctrl_mouse_down_at(terminal, down_position, cx);
                ctrl_mouse_drag_to(terminal, up_position, cx);
                ctrl_mouse_up_at(terminal, up_position, cx);

                assert!(
                    any_event_matches!(terminal, InternalEvent::ProcessHyperlink(_, true)),
                    "Should have ProcessHyperlink event when dragging within hyperlink bounds"
                );
            });
        }

        impl<T: AsRef<str>> From<(T, RangeInclusive<(i32, usize)>, usize)> for HoveredWord {
            fn from(value: (T, RangeInclusive<(i32, usize)>, usize)) -> Self {
                let match_start = Point::new(value.1.start().0, value.1.start().1);
                let match_end = Point::new(value.1.end().0, value.1.end().1);
                Self {
                    word: value.0.as_ref().to_string(),
                    word_match: Range::new(match_start, match_end),
                    id: value.2,
                }
            }
        }

        trait WithLineAndId {
            fn with_line(&self, line: i32) -> Self;
            fn with_id(&self, id: usize) -> Self;
            fn with_line_and_id(&self, line: i32, id: usize) -> Self;
        }

        impl WithLineAndId for HoveredWord {
            fn with_line(&self, line: i32) -> Self {
                Self::from((
                    self.word.clone(),
                    (line, self.word_match.start().column)..=(line, self.word_match.end().column),
                    self.id,
                ))
            }

            fn with_id(&self, id: usize) -> Self {
                Self {
                    word: self.word.clone(),
                    word_match: self.word_match,
                    id,
                }
            }

            fn with_line_and_id(&self, line: i32, id: usize) -> Self {
                Self::from((
                    self.word.clone(),
                    (line, self.word_match.start().column)..=(line, self.word_match.end().column),
                    id,
                ))
            }
        }

        struct HyperlinkVisualTestContext<'a, 'b> {
            terminal: &'a mut Terminal,
            window: &'a mut Window,
            cx: &'a mut Context<'b, Terminal>,
        }

        impl<'a, 'b> HyperlinkVisualTestContext<'a, 'b> {
            fn new(
                terminal: &'a mut Terminal,
                window: &'a mut Window,
                cx: &'a mut Context<'b, Terminal>,
            ) -> Self {
                Self {
                    terminal,
                    window,
                    cx,
                }
            }

            #[track_caller]
            fn assert_visible_lines_match(
                &self,
                expected_lines: impl IntoIterator<Item = &'static str>,
            ) {
                fn visible_lines(terminal: &Terminal) -> Vec<String> {
                    terminal.with_renderable_cells(|cells| {
                        let mut text_lines = Vec::new();
                        let linegroups = cells.into_iter().chunk_by(|cell| cell.point.line);
                        for (_, line) in linegroups.into_iter() {
                            let mut previous_cell_had_extras = false;
                            let mut text = String::new();
                            for IndexedCell { cell, .. } in line {
                                // Skip wide character spacers - they're just placeholders for the second cell of wide characters
                                if cell.is_wide_char_spacer() {
                                    continue;
                                }

                                // Skip spaces that follow cells with extras (emoji variation sequences)
                                if cell.character() == ' ' && previous_cell_had_extras {
                                    previous_cell_had_extras = false;
                                    continue;
                                }
                                // Update tracking for next iteration
                                previous_cell_had_extras =
                                    matches!(cell.zerowidth(), Some(chars) if !chars.is_empty());

                                text.push(cell.character());
                            }

                            text_lines.push(text.trim_end().to_string());
                        }

                        text_lines
                    })
                }

                let lines = visible_lines(self.terminal);
                let mut expected_lines = expected_lines.into_iter();
                for (line, text) in lines.into_iter().enumerate() {
                    let Some(expected_text) = expected_lines.next() else {
                        // More actual lines than expected lines, ignore
                        return;
                    };
                    assert_eq!(text, expected_text, "Mismatched text at line {line}");
                }

                assert!(expected_lines.next().is_none(), "Extra expected lines")
            }

            #[track_caller]
            fn assert_display_offset(&self, expected_display_offset: usize) {
                assert_eq!(
                    self.terminal.last_content().display_offset,
                    expected_display_offset,
                    "Mismatched display offset"
                );
            }

            #[track_caller]
            fn assert_hovered_word(&self, expected_hovered_word: Option<&HoveredWord>) {
                assert_eq!(
                    self.terminal.last_content().last_hovered_word.as_ref(),
                    expected_hovered_word,
                    "Mismatched hovered word"
                );
            }

            fn ctrl_mouse_move_to(&mut self, position: GpuiPoint<Pixels>) {
                self.ctrl_mouse_move(position, None);
            }

            fn ctrl_mouse_move(
                &mut self,
                position: GpuiPoint<Pixels>,
                pressed_button: Option<MouseButton>,
            ) {
                let modifiers = Modifiers::secondary_key(self.cx);
                let move_event = MouseMoveEvent {
                    position,
                    pressed_button,
                    modifiers,
                };
                self.window.simulate_mouse_move(position, self.cx);
                self.unthrottle();
                self.terminal
                    .mouse_move(&move_event, MouseInputMode::ReportToTerminal, self.cx);
            }

            fn try_modifiers_change(&mut self, modifiers: Modifiers) {
                self.window.set_modifiers(modifiers);
                self.unthrottle();
                self.terminal.try_modifiers_change(
                    &modifiers,
                    MouseInputMode::ReportToTerminal,
                    self.window,
                    self.cx,
                );
            }

            fn write_output_lines(&mut self, output: &str, repeat: usize) {
                for _ in 0..repeat {
                    self.terminal.write_output(output.as_bytes(), self.cx);
                    self.terminal.write_output(b"\n", self.cx);
                }
            }

            fn scroll_up_by_and_sync(&mut self, lines: usize) {
                self.terminal.scroll_up_by(lines);
                self.sync();
            }

            fn set_size_and_sync(&mut self, new_bounds: TerminalBounds) {
                self.terminal.set_size(new_bounds);
                self.sync();
            }

            fn sync(&mut self) {
                self.unthrottle();
                self.terminal
                    .sync(MouseInputMode::ReportToTerminal, self.window, self.cx);
            }

            fn unthrottle(&mut self) {
                // Suppress hyperlink throttling for testing
                self.terminal.suppress_hyperlink_throttle_once = true;
            }

            fn set_window_secondary_key(&mut self) {
                self.window.set_modifiers(Modifiers::secondary_key(self.cx));
            }

            fn clear_window_secondary_key(&mut self) {
                self.window.set_modifiers(default());
            }
        }

        struct TestView {
            wakeups: usize,
            notifies: usize,
            _terminal_subscriptions: Vec<Subscription>,
        }

        impl TestView {
            fn new(
                terminal: &Entity<Terminal>,
                window: &mut Window,
                cx: &mut Context<Self>,
            ) -> Self {
                Self {
                    wakeups: 0,
                    notifies: 0,
                    _terminal_subscriptions: Self::subscribe_for_terminal_events(
                        terminal, window, cx,
                    ),
                }
            }

            fn subscribe_for_terminal_events(
                terminal: &Entity<Terminal>,
                window: &mut Window,
                cx: &mut Context<TestView>,
            ) -> Vec<Subscription> {
                let terminal_subscription =
                    cx.observe_in(terminal, window, |test_view, terminal, window, cx| {
                        test_view.notifies += 1;
                        cx.update_entity(&terminal, |terminal, cx| {
                            terminal.suppress_hyperlink_throttle_once = true;
                            terminal.sync(MouseInputMode::ReportToTerminal, window, cx)
                        })
                    });
                let terminal_events_subscription = cx.subscribe_in(
                    terminal,
                    window,
                    |test_view, terminal, event, window, cx| match event {
                        Event::Wakeup => {
                            test_view.wakeups += 1;
                            cx.update_entity(terminal, |terminal, cx| {
                                terminal.suppress_hyperlink_throttle_once = true;
                                terminal.sync(MouseInputMode::ReportToTerminal, window, cx)
                            })
                        }
                        _ => {}
                    },
                );
                vec![terminal_subscription, terminal_events_subscription]
            }
        }

        struct Wakeups(usize);
        struct Notifies(usize);
        struct Expected(Wakeups, Notifies);

        #[track_caller]
        fn assert_wakeups_and_notifies(
            Expected(Wakeups(wakeups), Notifies(notifies)): Expected,
            test_view: &Entity<TestView>,
            cx: &mut VisualTestContext,
        ) {
            let (actual_wakeups, actual_notifies) = cx.update_entity(&test_view, |test_view, _| {
                (
                    std::mem::take(&mut test_view.wakeups),
                    std::mem::take(&mut test_view.notifies),
                )
            });
            assert_eq!(actual_wakeups, wakeups, "Mismatched wakeups");
            assert_eq!(actual_notifies, notifies, "Mismatced notifies");
        }

        struct TestEntities {
            terminal: Entity<Terminal>,
            test_view: Entity<TestView>,
        }

        impl TestEntities {
            fn new(terminal: &Entity<Terminal>, test_view: &Entity<TestView>) -> Self {
                Self {
                    terminal: terminal.clone(),
                    test_view: test_view.clone(),
                }
            }
        }

        #[track_caller]
        fn update_test_entities(
            TestEntities {
                terminal,
                test_view,
            }: &TestEntities,
            cx: &mut VisualTestContext,
            update: impl FnOnce(&mut HyperlinkVisualTestContext) -> Option<Expected>,
        ) {
            let expected = cx.update_window_entity(terminal, |terminal, window, cx| {
                update(&mut HyperlinkVisualTestContext::new(terminal, window, cx))
            });
            cx.run_until_parked();
            if let Some(expected) = expected {
                assert_wakeups_and_notifies(expected, test_view, cx)
            }
        }

        async fn init_ctrl_hover_hyperlink_test_with_window(
            cx: &mut TestAppContext,
        ) -> (TestEntities, HoveredWord, &mut VisualTestContext) {
            let (terminal, cx) = init_terminal_test_with_window(cx, b"");
            let test_view = cx.new_window_entity(|window, cx| TestView::new(&terminal, window, cx));
            let test_entities = TestEntities::new(&terminal, &test_view);
            let expected_hovered_word: HoveredWord = (ZED_DEV_STR, (0, 6)..=(0, 21), 0).into();
            update_test_entities(&test_entities, cx, |cx: &mut HyperlinkVisualTestContext| {
                // Set initial expected hovered word
                cx.write_output_lines(OUTPUT_ZED_DEV, 1);
                Some(Expected(Wakeups(2), Notifies(0)))
            });
            update_test_entities(&test_entities, cx, |cx: &mut HyperlinkVisualTestContext| {
                cx.assert_display_offset(0);
                cx.assert_visible_lines_match(vec![OUTPUT_ZED_DEV]);
                cx.set_window_secondary_key();
                cx.ctrl_mouse_move_to(ZED_DEV_PT);
                Some(Expected(Wakeups(0), Notifies(2)))
            });
            update_test_entities(&test_entities, cx, |cx: &mut HyperlinkVisualTestContext| {
                cx.assert_hovered_word(Some(&expected_hovered_word));
                None
            });
            (test_entities, expected_hovered_word, cx)
        }

        const OUTPUT_ZED_DEV: &str = "Visit https://zed.dev/ for more";
        const OUTPUT_NONE: &str = "None";
        const ZED_DEV_STR: &str = "https://zed.dev/";
        const ZED_DEV_PT: GpuiPoint<Pixels> = point(px(30.0), px(2.5));

        #[gpui::test]
        async fn test_ctrl_hover_in_mouse_mode(cx: &mut TestAppContext) {
            let (test_entities, hovered_word, cx) =
                init_ctrl_hover_hyperlink_test_with_window(cx).await;
            let steps: [(fn(&mut HyperlinkVisualTestContext), Option<HoveredWord>); 8] = [
                (
                    |cx| cx.terminal.write_output(b"\x1b[?1002h", cx.cx),
                    Some(hovered_word.clone()),
                ),
                (|cx| cx.ctrl_mouse_move_to(point(px(2.5), px(2.5))), None),
                (
                    |cx| cx.ctrl_mouse_move_to(ZED_DEV_PT),
                    Some(hovered_word.with_id(1)),
                ),
                (
                    |cx| cx.ctrl_mouse_move(ZED_DEV_PT, Some(MouseButton::Left)),
                    None,
                ),
                (
                    |cx| {
                        ctrl_mouse_down_at(cx.terminal, ZED_DEV_PT, cx.cx);
                        cx.ctrl_mouse_move(ZED_DEV_PT, Some(MouseButton::Left));
                    },
                    Some(hovered_word.with_id(2)),
                ),
                (
                    |cx| {
                        cx.cx
                            .update_global(|store: &mut settings::SettingsStore, cx| {
                                store.update_user_settings(cx, |settings| {
                                    settings
                                        .terminal
                                        .get_or_insert_default()
                                        .open_links_in_mouse_mode = Some(false);
                                });
                            });
                        cx.try_modifiers_change(Modifiers::secondary_key(cx.cx));
                    },
                    None,
                ),
                (|cx| cx.ctrl_mouse_move_to(ZED_DEV_PT), None),
                (|cx| cx.write_output_lines(OUTPUT_ZED_DEV, 8), None),
            ];
            for (index, (step, expected)) in steps.into_iter().enumerate() {
                update_test_entities(&test_entities, cx, |cx| {
                    step(cx);
                    None
                });
                update_test_entities(&test_entities, cx, |cx| {
                    let content = &cx.terminal.last_content;
                    assert!(content.mode.intersects(Modes::MOUSE_MODE), "step {index}");
                    assert_eq!(content.last_hovered_word, expected, "step {index}");
                    None
                });
            }
        }

        #[gpui::test]
        async fn test_ctrl_hover_with_changing_content(cx: &mut TestAppContext) {
            let (test_entities, mut expected_hovered_word, cx) =
                init_ctrl_hover_hyperlink_test_with_window(cx).await;
            update_test_entities(&test_entities, cx, |cx: &mut HyperlinkVisualTestContext| {
                cx.write_output_lines(OUTPUT_ZED_DEV, 1);
                Some(Expected(Wakeups(2), Notifies(0)))
            });
            update_test_entities(&test_entities, cx, |cx: &mut HyperlinkVisualTestContext| {
                cx.assert_display_offset(0);
                cx.assert_visible_lines_match(vec![OUTPUT_ZED_DEV, OUTPUT_ZED_DEV]);
                // Existing hovered_word IS reused when viewport is static
                cx.assert_hovered_word(Some(&expected_hovered_word));
                cx.write_output_lines(OUTPUT_ZED_DEV, 8);
                // Explicitly sync here, because the next sync will emit a wake up, which will
                // trigger another sync, and we need to check in-between them.
                cx.sync();
                cx.assert_display_offset(0);
                cx.assert_visible_lines_match(vec![
                    OUTPUT_ZED_DEV,
                    OUTPUT_ZED_DEV,
                    OUTPUT_ZED_DEV,
                    OUTPUT_ZED_DEV,
                    OUTPUT_ZED_DEV,
                ]);
                // Existing hovered_word IS NOT reused when viewport is changing (total lines changed,
                // but display offset did not have a corresponding change)
                cx.assert_hovered_word(None);
                // NOTE: 16 of these wakeups are from write_output() (2x8). The 17th is the important
                // one we are testing that comes from sync() and results in the hovered word being
                // set again, which we asserted below.
                Some(Expected(Wakeups(17), Notifies(1)))
            });
            update_test_entities(&test_entities, cx, |cx: &mut HyperlinkVisualTestContext| {
                cx.clear_window_secondary_key();
                // ...AND new hovered_word is set if secondary was held.
                expected_hovered_word = expected_hovered_word.with_id(expected_hovered_word.id + 1);
                cx.assert_hovered_word(Some(&expected_hovered_word));
                cx.set_window_secondary_key();
                for _ in 0..5 {
                    cx.write_output_lines(OUTPUT_ZED_DEV, 1);
                    cx.write_output_lines(OUTPUT_NONE, 1);
                }
                Some(Expected(Wakeups(21), Notifies(1)))
            });
            for _ in 0..5 {
                update_test_entities(&test_entities, cx, |cx: &mut HyperlinkVisualTestContext| {
                    // Should not have a hovered word from previous iteration
                    cx.assert_hovered_word(None);
                    cx.write_output_lines(OUTPUT_ZED_DEV, 1);
                    // Explicitly sync here, because the next sync will emit a wake up, which will
                    // trigger another sync, and we need to check in-between them.
                    cx.sync();
                    cx.assert_hovered_word(None);
                    None
                });
                update_test_entities(&test_entities, cx, |cx: &mut HyperlinkVisualTestContext| {
                    expected_hovered_word =
                        expected_hovered_word.with_id(expected_hovered_word.id + 1);
                    cx.assert_hovered_word(Some(&expected_hovered_word));
                    cx.write_output_lines(OUTPUT_NONE, 1);
                    // Explicitly sync here, because the next sync will emit a wake up, which will
                    // trigger another sync, and we need to check in-between them.
                    cx.sync();
                    cx.assert_hovered_word(None);
                    None
                });
            }
            assert_wakeups_and_notifies(
                Expected(Wakeups(30), Notifies(10)),
                &test_entities.test_view,
                cx,
            );
            update_test_entities(&test_entities, cx, |cx: &mut HyperlinkVisualTestContext| {
                cx.scroll_up_by_and_sync(3);
                // Existing hovered word IS NOT reused when scrolling
                cx.assert_hovered_word(None);
                cx.ctrl_mouse_move_to(ZED_DEV_PT);
                Some(Expected(Wakeups(0), Notifies(2)))
            });
            update_test_entities(&test_entities, cx, |cx: &mut HyperlinkVisualTestContext| {
                cx.assert_display_offset(3);
                cx.assert_visible_lines_match(vec![
                    OUTPUT_ZED_DEV,
                    OUTPUT_NONE,
                    OUTPUT_ZED_DEV,
                    OUTPUT_NONE,
                    OUTPUT_ZED_DEV,
                    OUTPUT_NONE,
                ]);
                None
            });
            update_test_entities(&test_entities, cx, |cx: &mut HyperlinkVisualTestContext| {
                expected_hovered_word =
                    expected_hovered_word.with_line_and_id(-3, expected_hovered_word.id + 2);
                cx.assert_hovered_word(Some(&expected_hovered_word));
                // Use an odd number of lines so the previous grid coordinate contains
                // OUTPUT_NONE after the scrollback coordinates shift.
                cx.write_output_lines(OUTPUT_ZED_DEV, 1);
                // All wakeups here are from write_output()
                Some(Expected(Wakeups(2), Notifies(0)))
            });
            update_test_entities(&test_entities, cx, |cx: &mut HyperlinkVisualTestContext| {
                cx.assert_display_offset(4);
                cx.assert_visible_lines_match(vec![
                    OUTPUT_ZED_DEV,
                    OUTPUT_NONE,
                    OUTPUT_ZED_DEV,
                    OUTPUT_NONE,
                    OUTPUT_ZED_DEV,
                    OUTPUT_NONE,
                ]);
                // Existing hovered word IS reused (and adjusted) when total lines changed, but
                // visible lines unchanged
                expected_hovered_word = expected_hovered_word.with_line(-4);
                cx.assert_hovered_word(Some(&expected_hovered_word));
                None
            });
        }

        #[gpui::test]
        async fn test_ctrl_hover_with_changing_bounds(cx: &mut TestAppContext) {
            let (test_entities, mut expected_hovered_word, cx) =
                init_ctrl_hover_hyperlink_test_with_window(cx).await;
            update_test_entities(&test_entities, cx, |cx: &mut HyperlinkVisualTestContext| {
                cx.set_size_and_sync(TerminalBounds::new(
                    px(5.0),
                    px(5.0),
                    Bounds {
                        origin: GpuiPoint::default(),
                        size: Size {
                            width: px(161.8),
                            height: px(61.8),
                        },
                    },
                ));
                cx.assert_display_offset(0);
                cx.assert_visible_lines_match(vec![OUTPUT_ZED_DEV]);
                // Existing hovered word IS NOT reused when bounds change
                cx.assert_hovered_word(None);
                Some(Expected(Wakeups(1), Notifies(2)))
            });
            update_test_entities(&test_entities, cx, |cx: &mut HyperlinkVisualTestContext| {
                cx.clear_window_secondary_key();
                // ...AND new hovered_word is set if secondary was held.
                expected_hovered_word = expected_hovered_word.with_id(expected_hovered_word.id + 1);
                cx.assert_hovered_word(Some(&expected_hovered_word));
                Some(Expected(Wakeups(0), Notifies(0)))
            });
        }

        #[gpui::test]
        async fn test_ctrl_hover_with_modifier_change_only(cx: &mut TestAppContext) {
            let (test_entities, mut expected_hovered_word, cx) =
                init_ctrl_hover_hyperlink_test_with_window(cx).await;
            for _ in 0..10 {
                update_test_entities(&test_entities, cx, |cx: &mut HyperlinkVisualTestContext| {
                    cx.try_modifiers_change(default());
                    Some(Expected(Wakeups(0), Notifies(0)))
                });
                update_test_entities(&test_entities, cx, |cx: &mut HyperlinkVisualTestContext| {
                    // Existing hovered_word cleared when secondary not held
                    cx.assert_hovered_word(None);

                    let modifiers = Modifiers::secondary_key(cx.cx);
                    cx.try_modifiers_change(modifiers);
                    Some(Expected(Wakeups(0), Notifies(2)))
                });
                update_test_entities(&test_entities, cx, |cx: &mut HyperlinkVisualTestContext| {
                    expected_hovered_word =
                        expected_hovered_word.with_id(expected_hovered_word.id + 1);
                    // hovered_word set when secondary is held
                    cx.assert_hovered_word(Some(&expected_hovered_word));
                    None
                });
            }
        }
    }

    /// Polls the terminal content until `expected` appears, or panics after ~1s.
    /// The PTY IO thread writes into the terminal grid independently of the
    /// GPUI executor, so we need a real-time polling loop to synchronize.
    async fn assert_content_eventually(
        terminal: &Entity<Terminal>,
        expected: &str,
        cx: &mut TestAppContext,
    ) {
        let mut content = String::new();
        for _ in 0..100 {
            content = terminal.update(cx, |term, _| term.get_content());
            if content.contains(expected) {
                return;
            }
            cx.background_executor
                .timer(Duration::from_millis(10))
                .await;
        }
        panic!("Expected terminal content to contain {expected:?}, got: {content}");
    }

    #[cfg(unix)]
    async fn assert_foreground_process_command_eventually(
        terminal: &Entity<Terminal>,
        expected: &str,
        cx: &mut TestAppContext,
    ) {
        let mut command_name = None;
        for _ in 0..100 {
            terminal.update(cx, |terminal, _| {
                if let TerminalType::Pty { info, .. } = &terminal.terminal_type {
                    info.load_for_test();
                }
            });
            command_name =
                terminal.update(cx, |terminal, _| terminal.foreground_process_command_name());
            if command_name.as_deref() == Some(expected) {
                return;
            }
            cx.background_executor
                .timer(Duration::from_millis(10))
                .await;
        }
        let process_info = terminal.update(cx, |terminal, _| match &terminal.terminal_type {
            TerminalType::Pty { info, .. } => format!(
                "pid={:?}, fallback_pid={:?}, has_current_info={}",
                info.pid(),
                info.pid_getter().fallback_pid(),
                info.current.read().is_some()
            ),
            TerminalType::DisplayOnly => "display-only".to_string(),
        });
        panic!(
            "Expected foreground process command name to be {expected:?}, got {command_name:?}; process info: {process_info:?}"
        );
    }

    /// Test that kill_active_task properly terminates both the foreground process
    /// and the shell, allowing wait_for_completed_task to complete and output to be captured.
    #[cfg(unix)]
    #[gpui::test]
    async fn test_kill_active_task_completes_and_captures_output(cx: &mut TestAppContext) {
        cx.executor().allow_parking();

        // Run a command that prints output then sleeps for a long time
        // The echo ensures we have output to capture before killing
        let terminal =
            build_test_terminal(cx, "echo", &["test_output_before_kill; sleep 60"]).await;

        assert_content_eventually(&terminal, "test_output_before_kill", cx).await;

        let wait_for_completion =
            terminal.read_with(cx, |terminal, cx| terminal.wait_for_completed_task(cx));

        // Kill the active task
        terminal.update(cx, |term, _cx| {
            term.kill_active_task();
        });

        // The exit status should indicate the process was killed (not a clean exit)
        let exit_status = wait_for_completion.await;
        assert!(
            exit_status.is_some(),
            "Should have received an exit status after killing"
        );

        // Verify that output captured before killing is still available
        let content = terminal.update(cx, |term, _| term.get_content());
        assert!(
            content.contains("test_output_before_kill"),
            "Output from before kill should be captured, got: {content}"
        );
    }

    /// Test that kill_active_task on a task that's not running is a no-op
    #[gpui::test]
    async fn test_kill_active_task_on_completed_task_is_noop(cx: &mut TestAppContext) {
        cx.executor().allow_parking();

        // Run a command that exits immediately
        let terminal = build_test_terminal(cx, "echo", &["done"]).await;

        // Wait for the command to complete naturally
        let exit_status =
            terminal.read_with(cx, |terminal, cx| terminal.wait_for_completed_task(cx));
        assert_eq!(exit_status.await, Some(ExitStatus::default()));

        assert_content_eventually(&terminal, "done", cx).await;

        // killing a completed task is a no-op.
        terminal.update(cx, |term, _cx| {
            term.kill_active_task();
        });

        // Content should still be there
        let content = terminal.update(cx, |term, _| term.get_content());
        assert!(
            content.contains("done"),
            "Output should still be present after no-op kill, got: {content}"
        );
    }

    mod perf {
        use super::{super::*, init_terminal_test_with_window};
        use gpui::{ScrollDelta, ScrollEvent, TestAppContext, VisualContext, point};
        use util::default;
        use util_macros::perf;

        #[perf]
        #[gpui::test]
        async fn scroll_long_line_benchmark(cx: &mut TestAppContext) {
            let (terminal, cx) =
                init_terminal_test_with_window(cx, "long line ".repeat(1000).as_bytes());
            let wobble = point(FIND_HYPERLINK_THROTTLE_PX, px(0.0));
            let mut scroll_by = |lines: i32| {
                cx.update_window_entity(&terminal, |terminal, window, cx| {
                    let bounds = terminal.last_content.terminal_bounds.bounds;
                    let center = bounds.origin + bounds.center();
                    let position = center + wobble * lines as f32;

                    terminal.mouse_move(
                        &MouseMoveEvent {
                            position,
                            ..default()
                        },
                        MouseInputMode::ReportToTerminal,
                        cx,
                    );

                    terminal.scroll_wheel(
                        &ScrollEvent {
                            position,
                            delta: ScrollDelta::Lines(GpuiPoint::new(0.0, lines as f32)),
                            ..default()
                        },
                        1.0,
                        MouseInputMode::ReportToTerminal,
                    );

                    assert!(
                        terminal
                            .events
                            .iter()
                            .any(|event| matches!(event, InternalEvent::Scroll(_))),
                        "Should have Scroll event when scrolling within terminal bounds"
                    );
                    terminal.sync(MouseInputMode::ReportToTerminal, window, cx);
                });
            };

            for _ in 0..20000 {
                scroll_by(1);
                scroll_by(-1);
            }
        }

        #[test]
        fn test_num_lines_float_precision() {
            let line_heights = [
                20.1f32, 16.7, 18.3, 22.9, 14.1, 15.6, 17.8, 19.4, 21.3, 23.7,
            ];
            for &line_height in &line_heights {
                for n in 1..=100 {
                    let height = n as f32 * line_height;
                    let bounds = TerminalBounds::new(
                        px(line_height),
                        px(8.0),
                        Bounds {
                            origin: GpuiPoint::default(),
                            size: Size {
                                width: px(800.0),
                                height: px(height),
                            },
                        },
                    );
                    assert_eq!(
                        bounds.num_lines(),
                        n,
                        "num_lines() should be {n} for height={height}, line_height={line_height}"
                    );
                }
            }
        }

        #[test]
        fn test_num_columns_float_precision() {
            let cell_widths = [8.1f32, 7.3, 9.7, 6.9, 10.1];
            for &cell_width in &cell_widths {
                for n in 1..=200 {
                    let width = n as f32 * cell_width;
                    let bounds = TerminalBounds::new(
                        px(20.0),
                        px(cell_width),
                        Bounds {
                            origin: GpuiPoint::default(),
                            size: Size {
                                width: px(width),
                                height: px(400.0),
                            },
                        },
                    );
                    assert_eq!(
                        bounds.num_columns(),
                        n,
                        "num_columns() should be {n} for width={width}, cell_width={cell_width}"
                    );
                }
            }
        }
    }

    async fn make_display_only_terminal(cx: &mut TestAppContext) -> Terminal {
        cx.update(|cx| {
            TerminalBuilder::new_display_only(
                SettingsCursorShape::Block,
                AlternateScroll::On,
                None,
                0,
                cx.background_executor(),
                PathStyle::local(),
            )
        })
        .terminal
    }

    #[gpui::test]
    async fn test_cwd_at_line_empty_history_returns_none(cx: &mut TestAppContext) {
        let terminal = make_display_only_terminal(cx).await;
        assert_eq!(terminal.cwd_at_line(0, 0), None);
    }

    #[gpui::test]
    async fn test_cwd_at_line_returns_cwd_for_line_at_or_after_recorded_position(
        cx: &mut TestAppContext,
    ) {
        let mut terminal = make_display_only_terminal(cx).await;
        let working_directory_a = PathBuf::from("/home/user/project_a");
        terminal.cwd_history.push(CwdHistoryEntry {
            scrollback_position: 5,
            working_directory: working_directory_a.clone(),
        });

        // click_pos = history_size(5) + line(3) = 8 >= 5
        assert_eq!(
            terminal.cwd_at_line(3, 5),
            Some(working_directory_a.clone())
        );
        // click_pos = history_size(5) + line(0) = 5 == 5 (exact match)
        assert_eq!(terminal.cwd_at_line(0, 5), Some(working_directory_a));
    }

    #[gpui::test]
    async fn test_cwd_at_line_ignores_history_at_scrollback_cap(cx: &mut TestAppContext) {
        let mut terminal = make_display_only_terminal(cx).await;
        terminal.scrolling_history = 10;
        terminal.cwd_history.push(CwdHistoryEntry {
            scrollback_position: 0,
            working_directory: PathBuf::from("/stale/cwd"),
        });

        assert_eq!(terminal.cwd_at_line(-5, 10), None);
    }

    #[gpui::test]
    async fn test_cwd_at_line_returns_none_when_line_is_before_any_recorded_cwd(
        cx: &mut TestAppContext,
    ) {
        let mut terminal = make_display_only_terminal(cx).await;
        terminal.cwd_history.push(CwdHistoryEntry {
            scrollback_position: 10,
            working_directory: PathBuf::from("/home/user/project_a"),
        });

        // click_pos = 0 + 3 = 3 < 10, no match, falls back to working_directory (None)
        assert_eq!(terminal.cwd_at_line(3, 0), None);
    }

    #[gpui::test]
    async fn test_cwd_at_line_selects_most_recent_cwd_before_click(cx: &mut TestAppContext) {
        let mut terminal = make_display_only_terminal(cx).await;
        let working_directory_a = PathBuf::from("/home/user/project_a");
        let working_directory_b = PathBuf::from("/home/user/project_b");
        let working_directory_c = PathBuf::from("/home/user/project_c");
        terminal.cwd_history.push(CwdHistoryEntry {
            scrollback_position: 0,
            working_directory: working_directory_a.clone(),
        });
        terminal.cwd_history.push(CwdHistoryEntry {
            scrollback_position: 10,
            working_directory: working_directory_b.clone(),
        });
        terminal.cwd_history.push(CwdHistoryEntry {
            scrollback_position: 20,
            working_directory: working_directory_c.clone(),
        });

        // click_pos=5: between 0 and 10, working_directory_a
        assert_eq!(terminal.cwd_at_line(5, 0), Some(working_directory_a));
        // click_pos=15: between 10 and 20, working_directory_b
        assert_eq!(terminal.cwd_at_line(15, 0), Some(working_directory_b));
        // click_pos=25: after 20, working_directory_c
        assert_eq!(terminal.cwd_at_line(25, 0), Some(working_directory_c));
    }

    #[gpui::test]
    async fn test_record_cwd_change_stores_entry_at_current_cursor_position(
        cx: &mut TestAppContext,
    ) {
        let mut terminal = make_display_only_terminal(cx).await;
        let working_directory = PathBuf::from("/tmp/test");
        terminal.record_cwd_change(working_directory.clone());

        assert_eq!(terminal.cwd_history.len(), 1);
        let entry = &terminal.cwd_history[0];
        assert_eq!(entry.scrollback_position, 0);
        assert_eq!(entry.working_directory, working_directory);
    }

    #[gpui::test]
    async fn test_record_cwd_change_uses_command_boundary(cx: &mut TestAppContext) {
        let mut terminal = make_display_only_terminal(cx).await;
        terminal.write_input(b"\r".to_vec());
        assert_eq!(terminal.pending_cwd_boundary, Some(0));

        let working_directory = PathBuf::from("/tmp/test");
        terminal.record_cwd_change(working_directory.clone());

        assert_eq!(terminal.pending_cwd_boundary, None);
        assert_eq!(
            terminal.cwd_history,
            vec![CwdHistoryEntry {
                scrollback_position: 0,
                working_directory,
            }]
        );
    }

    #[gpui::test]
    async fn test_remote_terminal_does_not_record_local_cwd(cx: &mut TestAppContext) {
        let mut terminal = make_display_only_terminal(cx).await;
        terminal.is_remote_terminal = true;
        terminal.write_input(b"\r".to_vec());
        terminal.record_cwd_change(PathBuf::from("/local/ssh/cwd"));

        assert_eq!(terminal.pending_cwd_boundary, None);
        assert!(terminal.cwd_history.is_empty());
        assert_eq!(terminal.cwd_at_line(0, 0), None);
    }

    #[gpui::test]
    async fn test_reset_cwd_history_discards_stale_coordinates(cx: &mut TestAppContext) {
        let mut terminal = make_display_only_terminal(cx).await;
        terminal.cwd_history.push(CwdHistoryEntry {
            scrollback_position: 42,
            working_directory: PathBuf::from("/tmp/test"),
        });
        terminal.pending_cwd_boundary = Some(43);

        terminal.reset_cwd_history();

        assert!(terminal.cwd_history.is_empty());
        assert_eq!(terminal.pending_cwd_boundary, None);
    }
}

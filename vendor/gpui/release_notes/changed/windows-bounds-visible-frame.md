gpui_platform_windows: `Window::bounds`, `Window::window_bounds`,
`Window::set_bounds` and `WindowOptions::window_bounds` use the window's visible
frame, as on macOS, instead of the client area. Windows [open with a smaller
content area](#migration) for the same requested size. Saving and restoring
bounds now accounts for a taskbar at the top or left of the monitor.

## Size windows by their frame on Windows

On Windows, the bounds GPUI reports and accepts now cover the visible frame: a
native titlebar and the 1 px visible border, but not the invisible resize
borders. This matches macOS. `Window::resize` and `Window::viewport_size` still
use the content area.

If you open a window at a fixed size, its content area is now smaller by the
1 px border and any native titlebar. To keep the previous content size, call
`Window::resize` with the content size after opening, or compute the frame size
from the difference between `Window::bounds` and `Window::viewport_size`.

Bounds saved by an earlier version are client rects. Reopening them makes the
window smaller once, by the 1 px border and any native titlebar. Bounds saved
after upgrading reopen the window where it was.

If you derive the screen position of window content from `Window::bounds`,
account for the frame, as you already had to on macOS.

When saved maximized or fullscreen bounds fit several displays with different
scale factors, GPUI restores to the requested display first. The window can then
restore to a different display than the one it restored to before it closed.

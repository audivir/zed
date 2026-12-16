gpui: `TextLayout` uses prepaint alignment for painting and hit testing.
`WindowTextSystem::shape_text` counts hard and soft rows toward `line_clamp`.
[Update custom text placement and clamping](#migration).

## Update custom text placement and clamping

If you use `div().text_center()` or `div().text_right()` as in
`crates/gpui/examples/text_layout.rs`, GPUI handles alignment for you.
If you implement a custom element, apply its text alignment during prepaint.
Setting it only during paint no longer moves the text.

Remove any manual alignment offsets from `TextLayout` queries. Before, you
might have shifted the pointer and caret by the same amount:

```rust
let index = layout.index_for_position(pointer - offset);
let caret = layout.position_for_index(byte_index).map(|p| p + offset);
```

After, pass the window position directly. GPUI accounts for each row's width:

```rust
let index = layout.index_for_position(pointer);
let caret = layout.position_for_index(byte_index);
```

If you paint a `WrappedLine` yourself, use `line.placed(line_height, align, width)`
for queries relative to the line's origin. Pass the same alignment and
available width you use to paint. At a soft wrap, `WrapAffinity::Upstream`
puts the caret at the end of the preceding row and `WrapAffinity::Downstream`
puts it at the start of the next one.

`WindowTextSystem::shape_text` now counts explicit newlines and soft wraps
toward `line_clamp`. A limit of zero returns no lines. If you need every
hard line for editing or indexing, pass `None` for the clamp and keep the
display limit separate. A clamped layout can omit whole lines, and its last
row can still overflow horizontally.

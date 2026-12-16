gpui: Screenshot and headless rendering APIs now return `gpui::BgraImage`
instead of `image::RgbaImage`. [Update pixel access and screenshot export](#migration).

## Read screenshots in BGRA order

`capture_screenshot`, `render_to_image` and `render_scene_to_image` return
tightly packed, top-to-bottom BGRA8 pixels with straight alpha. If you implement
`PlatformHeadlessRenderer` or `PlatformWindow`, return `BgraImage::from_bgra`
for straight-alpha pixels or `BgraImage::from_premultiplied_bgra` for
premultiplied render targets.

Use `image.size()` for dimensions in device pixels. Replace `image.as_raw()`
with `image.as_bytes()` and read the first channel as blue, not red.
`image.pixels()` returns a slice of `[blue, green, red, alpha]` arrays.

If you previously saved a screenshot with `image.save(path)?`, depend directly
on `image` 0.25.10 or later with the desired encoder enabled. Convert in place
at the point of export:

```rust
let size = image.size();
let rgba = image::RgbaImage::from_raw_bgra(
    size.width.into(),
    size.height.into(),
    image.into_bytes(),
).expect("BgraImage has exactly four bytes per pixel");
rgba.save(path)?;
```

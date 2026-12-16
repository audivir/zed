gpui: `ImageFormat` is no longer a `Copy` enum. It accepts custom image MIME types independently of decoder support. [Update format checks and clipboard preferences](#migration).

## Use MIME-based image formats

Replace `ImageFormat::Png` with `ImageFormat::PNG` (and likewise for the other formats). The old names remain as deprecated constants for one release. They work as values, not enum patterns. Replace `matches!(format, ImageFormat::Png)` with `format == ImageFormat::PNG`. For multiple cases, match `format.mime_type()` with a fallback for other MIME types.

Borrow the format or clone it when you need a second owned value. `mime_type()` now returns a string borrowed from the format, not a `&'static str`. Neither `mime_type()` nor `extension()` is a `const fn` anymore. `Image::id()` now includes the declared format as well as the bytes.

`ImageFormat::extension()` is deprecated. When naming a file, map `format.mime_type()` to an extension in your application. For file picker filters, use `Img::extensions_for(cx)` to list supported extensions. The deprecated method remains available for one release and returns `"bin"` for formats outside the original nine.

`ImageFormat::from_mime_type("image/jxl")` now succeeds even if no JPEG XL decoder is installed. Parsing normalizes casing and aliases and ignores MIME parameters. Do not use parsing or `ImageFormat::iter()` to check decoder support: iteration still lists only the original built-in formats.

`ImageDecoder::formats()` lists the raster formats a decoder advertises, most preferred first. It defaults to an empty slice and is independent of `extensions()`. Installing a decoder does not change clipboard preferences. To use its advertised order, configure both before launch:

```rust
app.with_clipboard_image_preferences(decoder.formats())
    .with_image_decoder(decoder)
```

Alternatively, pass your own list, such as `&[ImageFormat::TIFF, ImageFormat::PNG]`. Preferences rank representations of the same image, not separate files. Unlisted image formats remain eligible even if the decoder cannot display them. Without explicit preferences, Windows preserves the source's order among built-in formats before trying custom formats. For browser custom formats such as `web image/jxl`, specify `image/jxl` in the preference list.

Clipboard reads skip unavailable or empty image transfers. They do not try to decode the bytes, so a later decoding error does not select another representation.

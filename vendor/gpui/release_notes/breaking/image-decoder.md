gpui: `Application::with_image_decoder` lets applications replace the built-in raster decoder. The new `image` feature is on by default. [Configure image support](#migration) if you disable defaults, set window icons, or use `image` crate types directly.

## Configure image support

With default features, ordinary `img(...)` calls need no changes. If you already disable defaults, enable `image` on `gpui_platform` to keep the built-in decoder. This also enables `gpui/image`. If you depend only on `gpui`, enable `image` there.

To omit the built-in decoder, disable default features on both crates, retaining any other features your application needs. Without a decoder, GPUI still renders SVGs and predecoded frames. The `headless-renderer`, `test-support` and `bench-support` features do not require the `image` crate.

To install a custom decoder, pass an `Arc<dyn ImageDecoder>` to `Application::with_image_decoder`. Your decoder must enforce `ImageDecodeLimits` before allocating frames and return an error for invalid data in a recognized format.

The `format` argument to `ImageDecoder::decode` determines how to handle unrecognized input:

- `None`: Identify the format from the bytes. For local, remote and embedded resources, return `Ok(None)` if you don't recognize the bytes so GPUI can try SVG.
- `Some(format)`: Decode using the declared format, as for clipboard images. If you don't support it, return `Ok(None)`. GPUI reports an unsupported format instead of trying SVG. Declared SVGs bypass the raster decoder.

For direct decoding use `image.to_image_data_with(cx.svg_renderer(), cx.image_decoder().as_ref())`; `to_image_data` uses the built-in decoder.

In headless, visual test, and benchmark contexts, call `cx.update(|app| app.set_image_decoder(decoder))` before loading images. Replace `Img::extensions()` with `Img::extensions_for(cx)` to query the installed decoder's filename extensions plus SVG. The built-in decoder no longer lists TGA because it cannot identify TGA from resource bytes.

`WindowOptions::icon` and `WindowParams::icon` now take `Option<Arc<BgraImage>>`. With `gpui/image`, replace `Some(Arc::new(icon))` for an owned `image::RgbaImage` with `Some(Arc::new(BgraImage::from_rgba(icon)?))`. With raw BGRA pixels use `BgraImage::from_bgra(width, height, pixels)?`.

For playback, pair a `BgraImage` with a duration using `ImageFrame { image, delay }`, or use `ImageFrame::from_bgra` for raw bytes. Pass the frames to `RenderImage::from_frames`. Replace `Duration::from(image.delay(index))` with `image.frame_duration(index)`. `RenderImage::new` and the deprecated `RenderImage::delay` require `gpui/image`.

Match `ImageCacheError::Other` for raster decoder errors. Converting an `image::ImageError` now preserves the cause there instead of producing the deprecated `ImageCacheError::Image` variant. Use `error.downcast_ref::<image::ImageError>()` on the `Other` payload if you need the concrete error. The old variant remains available with `gpui/image` for one release.

Raster content inside SVGs uses `resvg` rather than the application decoder and requires `gpui/image`. Windows uses system codecs for clipboard PNG conversion independently of this feature.

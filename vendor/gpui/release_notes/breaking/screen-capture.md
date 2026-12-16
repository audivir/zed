gpui: Remove the `screen-capture` feature and APIs. [Move screen capture into your app](#migration) using a platform API or capture library. ([#401](https://github.com/zed-industries/gpui/pull/401))

## Move screen capture into your app

GPUI no longer lists capture sources or streams frames. If you enabled
`screen-capture` but never used it, remove the feature from your dependencies.
For example, change this workspace dependency:

```toml
gpui = { workspace = true, features = ["screen-capture"] }
```

to:

```toml
gpui = { workspace = true }
```

Remove the feature from `gpui_platform`, `gpui_platform_macos`,
`gpui_platform_windows` and `gpui_platform_linux` wherever you enable it.
If you share screens, you also need to replace the capture implementation:

1. Choose a capture API for each platform you support, such as ScreenCaptureKit
   on macOS, `windows-capture` on Windows or `scap` on Linux.
2. Replace `App::is_screen_capture_supported` and `App::screen_capture_sources`
   with your provider's support check and source picker. Use its source and
   metadata types instead of `ScreenCaptureSource` and `SourceMetadata`.
3. Keep the provider's stream in your app and stop it when sharing ends.
   Replace `ScreenCaptureStream` and `ScreenCaptureFrame` with the provider's
   types. On macOS, you can still draw a `CVPixelBuffer` with `gpui::surface()`.
4. In tests, inject a fake provider instead of calling
   `TestAppContext::set_screen_capture_sources`. Supply your own test sources
   and streams in place of `TestScreenCaptureSource` and `TestScreenCaptureStream`.

For an example that keeps the previous implementation, see
[how Zed moved screen capture out of GPUI](https://github.com/zed-industries/zed/pull/68151).

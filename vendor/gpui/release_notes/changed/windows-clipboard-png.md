gpui_platform_windows: Copying a raster image now uses Windows Imaging Component
to offer a PNG alongside the original bytes, even without `gpui/image`. The PNG
represents the first frame and depends on installed codecs. If conversion fails,
the original format remains available. An explicitly supplied PNG takes precedence.

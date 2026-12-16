gpui_platform_apple: Support cross-compiling Apple targets from non-Apple hosts
via `GPUI_SHADERS_DIR` (or `runtime_shaders` natively on any host), emit
`shaders.sha256` input digests alongside compiled Metal and `gpui_renderer_d3d11`
D3D11 shaders, and verify `GPUI_SHADERS_DIR/shaders.sha256` to reject stale
precompiled shader archives.

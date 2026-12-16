gpui_platform_apple: Moved `gpui_platform_apple::metal_renderer` to the
`gpui_renderer_metal` crate. If you used that module directly, add the new
dependency, update imports to `gpui_renderer_metal`, and move `runtime_shaders`,
`headless-renderer`, `test-support`, and `bench-support` features to it.
Apps using only `gpui_platform` need no changes.

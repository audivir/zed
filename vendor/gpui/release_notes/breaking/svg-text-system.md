gpui: `SvgRenderer::new` now takes an `Arc<TextSystem>` after the asset source.
SVG text uses the same fonts and fallback rules as the application instead of
scanning system fonts separately. [Update standalone SVG renderers](#migration).

## Use the application's text system for SVGs

Prefer `cx.svg_renderer()` in application code. If you construct a renderer
yourself, replace `SvgRenderer::new(assets)` with
`SvgRenderer::new(assets, cx.text_system().clone())`. Register bundled fonts
with `TextSystem::add_fonts` before loading SVGs. The renderer no longer reads
IBM Plex Sans or Lilex from hardcoded asset paths.

The platform font descriptor supports weight and style but not `font-stretch`.
SVGs that select a width within a family may render with the normal width.

Custom `PlatformTextSystem` implementations must provide `font_data` to
render SVG text. Implement `generic_font_family` and `fallback_font` to
support generic family names and missing glyphs. Browser-only Canvas fonts
do not expose font bytes; register those fonts with GPUI to use them in SVGs.

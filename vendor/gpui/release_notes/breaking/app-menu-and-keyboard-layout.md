gpui: `App` now owns the menu bar, and keyboard layouts provide their key
mappers. [Migrate menu code and custom platforms](#migration).

## Migrate menu code and custom platforms

Use `Menu`, `MenuItem` and `OsMenu` instead of their deprecated `Owned` aliases.
Remove `.owned()` calls. `MenuItem::Action` uses `SharedString` for its name;
convert a `String` with `.into()` when constructing it.

Use `App::set_menus` and `App::get_menus` instead of calling the platform
directly. On every platform `get_menus()` returns `None` until the first
`set_menus` call, then the last menus supplied, including `Some(vec![])`
for an explicitly empty menu bar. This no longer indicates native menu support.

Custom platforms should replace `Platform::set_menus(Vec<Menu>, …)` with
`Platform::install_menus(&[Menu], …)` if they install native menus. Remove
`Platform::get_menus` and move any `Platform::keyboard_mapper` override to
`PlatformKeyboardLayout::mapper`. GPUI no longer calls these deprecated hooks.

gpui: `Platform` now provides defaults for hiding and showing other apps,
mixed file and directory selection, thermal state, dock menus, and sleep and wake
notifications. `App::hide_other_apps` and
`App::unhide_other_apps` now do nothing instead of panicking on Windows.

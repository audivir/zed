gpui_platform_macos: Validating or choosing a menu item whose tag has no GPUI
action no longer hangs the app. This happened with menu items an application
adds through AppKit, such as an Edit menu item for `copy:` that reaches the
application delegate.

gpui_platform_macos: Menu items marked `disabled` stay disabled when their
action has a handler. They were enabled whenever the action was available, so
`MenuItem::disabled` only took effect for actions without one.

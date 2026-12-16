gpui: Add `Window::set_bounds` and `PlatformWindow::set_bounds` to move and resize
an open window, optionally onto another display. They take bounds as
`Window::bounds` reports them, so restoring saved bounds doesn't move the window.
On platforms that can't position top-level windows, such as Wayland, the web and
iOS, they only resize.

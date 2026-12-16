gpui_platform_macos: Open windows with `WindowOptions::window_bounds` as their
frame, matching `Window::bounds`. Windows with an opaque titlebar no longer grow
by the titlebar height each time saved bounds are restored. Their content area is
now smaller than the requested size by the titlebar height.

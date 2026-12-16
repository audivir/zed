gpui_platform_linux: Text that uses `TextRenderingMode::PlatformDefault` now
follows the desktop's `font-antialiasing` and `font-rgba-order` settings on
Wayland and X11, as GNOME and xdg-desktop-portal-gtk report them through the
settings portal. Their default is grayscale, so on those desktops such text
now renders in grayscale, like GTK applications. Subpixel antialiasing is used
only for horizontal RGB panels.

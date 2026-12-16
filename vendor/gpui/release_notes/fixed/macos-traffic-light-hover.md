gpui_platform_macos: Show the traffic lights' hover glyphs whenever the pointer
is over the buttons in a window that sets `traffic_light_position`. AppKit
kept tracking the hover over the buttons' default position, so the glyphs
appeared only where the old and new positions overlapped and flickered as the
pointer moved.

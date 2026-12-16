gpui: `InteractiveText` links still trigger when mouse-down and mouse-up happen
without a repaint in between, like on a touch tap or a fast click. Releasing
outside the link clears the press, and secondary mouse buttons are ignored.

gpui: Replace `WindowParams::bounds` with `window_bounds: WindowBounds`. Custom backends must [apply the initial window state in `Platform::open_window`](#migration). ([#350](https://github.com/zed-industries/gpui/pull/350))

## Apply the initial window state in your backend

If you implement `Platform::open_window`, your backend now opens the window
in the requested state. Apps that use GPUI's built-in backends need no changes.

Before, your backend read `params.bounds` and `Window::new` applied the state
after `open_window` returned:

```rust
let window = create_window(params.bounds)?;
```

After, pass the restore bounds to your window constructor and apply the state
before returning the window. Here `create_window` stands for your backend's
constructor:

```rust
let window = create_window(params.window_bounds.get_bounds())?;
match params.window_bounds {
    gpui::WindowBounds::Windowed(_) => {}
    gpui::WindowBounds::Maximized(_) => window.zoom(),
    gpui::WindowBounds::Fullscreen(_) => window.toggle_fullscreen(),
}
```

Interpret the bounds the way your `PlatformWindow::bounds` reports them, for
example as the outer frame if `bounds` includes a titlebar. Bounds saved from
`Window::window_bounds` then reopen the window where it was.

If your native constructor already applies the requested state, skip the
toggle or you'll undo it. Check that leaving fullscreen or restoring a
maximized window returns it to the supplied bounds.

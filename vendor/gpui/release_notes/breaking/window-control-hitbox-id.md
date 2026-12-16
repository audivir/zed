gpui: `Window::insert_window_control_hitbox` now takes a `HitboxId` instead
of a `Hitbox`. Pass `hitbox.id` instead of `hitbox` or `hitbox.clone()`.

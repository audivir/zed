gpui: Remove `BackgroundExecutor::scoped`, `BackgroundExecutor::scoped_priority` and `Scope`. [Move owned inputs into background tasks and await their handles](#migration). ([#482](https://github.com/zed-industries/gpui/pull/482))

## Replace scoped background tasks

If you use `BackgroundExecutor::scoped` or `scoped_priority`, move owned
inputs into each task and await the task handles together. GPUI removes
`Scope` because forgetting the scope future could let tasks outlive data
they borrowed.

Before, each task could borrow a path from a `Vec<PathBuf>` and write its
result into a borrowed slot:

```rust
let mut sizes = vec![0; paths.len()];
executor
    .scoped(|scope| {
        for (path, size) in paths.iter().zip(&mut sizes) {
            scope.spawn(async move {
                *size = std::fs::metadata(path).expect("read file metadata").len();
            });
        }
    })
    .await;
```

After, return each size from the task. `join_all` from the `futures` crate
collects the results in input order, even if the tasks finish out of order:

```rust
let tasks = paths.into_iter().map(|path| {
    executor.spawn(async move {
        std::fs::metadata(path).expect("read file metadata").len()
    })
});
let sizes = futures::future::join_all(tasks).await;
```

If you still need `paths`, use `paths.iter().cloned()` instead of
`paths.into_iter()`. For `scoped_priority`, pass the priority to each task
with `executor.spawn_with_priority(priority, future)`.

Dropping the `join_all` future requests cancellation of its tasks but doesn't
wait for them to stop. If you need to know that all work has finished before
you release a resource, await the handles before releasing it.

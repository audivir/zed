gpui: `FontFeatures` now stores `FontFeatureTag`s in a private field. [Parse tags before constructing `FontFeatures`](#migration) and read them with `tag_value_list()`. ([#430](https://github.com/zed-industries/gpui/pull/430))

## Parse font feature tags

If you build `FontFeatures` from settings, validate each tag when you read
the settings. Previously, invalid tags could prevent fonts from loading on
Linux and the web but pass unchecked on macOS and Windows.

Before, you could store a `String` directly:

```rust
let features = gpui::FontFeatures(std::sync::Arc::new(vec![(name, 1)]));
```

After, parse the name and report the error to the caller if it isn't four
ASCII letters or digits:

```rust
let tag = name.parse::<gpui::FontFeatureTag>()?;
let features = gpui::FontFeatures::new([(tag, 1)]);
```

For a fixed tag, use a constant such as `gpui::FontFeatureTag::CALT` or
`const LIGA: gpui::FontFeatureTag = gpui::FontFeatureTag::expect_valid(*b"liga");`.
Replace reads of `features.0` with `features.tag_value_list()`. Each pair
now contains a `FontFeatureTag` and a `u32`. Use `tag.as_ref()` for a `&str`
or format the tag with `Display`.

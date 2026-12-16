gpui: `gpui` now declares `links = "gpui"` on all platforms. Cargo rejects
dependency graphs with multiple copies of `gpui` that declare this link.
Update direct and transitive dependencies to use the same `gpui` version
and source. ([#431](https://github.com/zed-industries/gpui/pull/431))

gpui: `img` with a filesystem path and `svg().external_path(...)` load
referenced images before painting. Relative paths now resolve from the SVG's
directory, not the working directory. For downloaded, embedded or in-memory
SVGs, embed images as data URLs instead of referencing files.

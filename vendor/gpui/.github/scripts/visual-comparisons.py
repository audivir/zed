"""Write data/comparisons.json for the latest and baseline sets in a visual site."""

import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path

from PIL import Image, ImageChops


def image_paths(site):
    index = json.loads((site / "data/index.json").read_text(encoding="utf-8"))
    files = defaultdict(dict)
    for kind in ("latest", "baseline"):
        entry = index[kind]
        if entry is None:
            continue
        for os, directory in entry["sets"].items():
            path = site / directory
            manifest = json.loads((path / "manifest.json").read_text(encoding="utf-8"))
            for image in manifest["images"]:
                file = image["file"]
                files[file][f"{kind}:{os}"] = path / file
    return files


def delta_histogram(first, second):
    # Match compare_images: a pixel differs at tolerance t iff its largest
    # absolute RGBA channel delta is > t.
    r, g, b, a = ImageChops.difference(first, second).split()
    maximum = ImageChops.lighter(ImageChops.lighter(r, g), ImageChops.lighter(b, a))
    counts = maximum.histogram()
    while counts and counts[-1] == 0:
        counts.pop()
    return counts


def compare_file(paths):
    # Decode once per source and keep only this file's images in memory.
    images = {}
    for source, path in sorted(paths.items()):
        try:
            with Image.open(path) as image:
                images[source] = image.convert("RGBA")
        except FileNotFoundError:
            continue

    sizes = {source: image.size for source, image in images.items()}
    pairs = {
        f"{a}|{b}": delta_histogram(images[a], images[b])
        for a, b in combinations(images, 2)
        if sizes[a] == sizes[b]
    }
    return {"sizes": sizes, "pairs": pairs}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("site", type=Path)
    site = parser.parse_args().site

    comparisons = {}
    for file, paths in sorted(image_paths(site).items()):
        comparison = compare_file(paths)
        if comparison["sizes"]:
            comparisons[file] = comparison
    with (site / "data/comparisons.json").open("w", encoding="utf-8") as output:
        json.dump(comparisons, output, separators=(",", ":"))
        output.write("\n")


if __name__ == "__main__":
    main()

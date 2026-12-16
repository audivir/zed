import itertools
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from PIL import Image


GENERATOR = Path(__file__).with_name("visual-comparisons.py")


class VisualComparisonsTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.site = Path(temp.name)
        (self.site / "data").mkdir()

    def render_set(self, kind, os, images, *, missing=()):
        directory = Path("data") / kind / f"set-{os}"
        path = self.site / directory
        path.mkdir(parents=True)
        for file, image in images.items():
            image.save(path / file)
        (path / "manifest.json").write_text(
            json.dumps({"images": [{"file": file} for file in (*images, *missing)]}),
            encoding="utf-8",
        )
        return directory.as_posix()

    def generate(self, *, latest, baseline):
        index = {"latest": latest, "baseline": baseline}
        (self.site / "data/index.json").write_text(json.dumps(index), encoding="utf-8")
        subprocess.run([sys.executable, GENERATOR, self.site], check=True)
        return json.loads(
            (self.site / "data/comparisons.json").read_text(encoding="utf-8")
        )

    def test_histogram_counts_the_largest_delta_in_all_four_channels(self):
        file = "scene.png"
        rgb = Image.new("RGB", (6, 1), (10, 20, 30))
        rgba = Image.new("RGBA", (6, 1))
        rgba.putdata(
            [
                (10, 20, 30, 255),  # identical
                (12, 21, 30, 255),  # red wins, not sum of red and green
                (10, 17, 30, 255),  # green wins, with a negative signed delta
                (10, 20, 34, 255),  # blue wins
                (10, 20, 30, 253),  # alpha wins
                (10, 20, 30, 0),  # maximum 8-bit delta
            ]
        )
        baseline = self.render_set("baseline", "linux", {file: rgb})
        latest = self.render_set("latest", "linux", {file: rgba})
        result = self.generate(
            latest={"sets": {"linux": latest}}, baseline={"sets": {"linux": baseline}}
        )
        self.assertEqual(
            result[file]["pairs"]["baseline:linux|latest:linux"],
            [1, 0, 2, 1, 1] + [0] * 250 + [1],
        )

    def test_uses_all_index_sources_and_skips_missing_or_differently_sized_pairs(self):
        common, other = "common.png", "other.png"
        image = Image.new("RGBA", (2, 3), (0, 0, 0, 255))
        wide = Image.new("RGBA", (3, 2), (0, 0, 0, 255))
        latest = {
            "linux": self.render_set("latest", "linux", {common: image}, missing=[other]),
            "Custom OS": self.render_set("latest", "Custom OS", {common: image, other: wide}),
            "windows": self.render_set("latest", "windows", {common: wide}),
        }
        baseline = {
            "macos": self.render_set("baseline", "macos", {common: image}),
            "linux": self.render_set("baseline", "linux", {common: image}),
        }
        self.render_set("latest", "not indexed", {common: image})
        result = self.generate(latest={"sets": latest}, baseline={"sets": baseline})
        sources = ["baseline:linux", "baseline:macos", "latest:Custom OS", "latest:linux"]
        self.assertEqual(
            result,
            {
                common: {
                    "sizes": {**dict.fromkeys(sources, [2, 3]), "latest:windows": [3, 2]},
                    "pairs": {
                        f"{a}|{b}": [6] for a, b in itertools.combinations(sources, 2)
                    },
                },
                other: {"sizes": {"latest:Custom OS": [3, 2]}, "pairs": {}},
            },
        )

    def test_compares_rgb_even_when_both_pixels_are_transparent(self):
        file = "scene.png"
        baseline = self.render_set(
            "baseline", "linux", {file: Image.new("RGBA", (1, 1), (12, 0, 0, 0))}
        )
        latest = self.render_set(
            "latest", "linux", {file: Image.new("RGBA", (1, 1), (10, 0, 0, 0))}
        )
        result = self.generate(
            latest={"sets": {"linux": latest}}, baseline={"sets": {"linux": baseline}}
        )
        self.assertEqual(result[file]["pairs"]["baseline:linux|latest:linux"], [0, 0, 1])

    def test_no_render_sets(self):
        self.assertEqual(self.generate(latest=None, baseline=None), {})


if __name__ == "__main__":
    unittest.main()

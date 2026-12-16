import { createHash } from "node:crypto";
import { readdir, readFile } from "node:fs/promises";
import { join } from "node:path";
import { defineCollection } from "astro:content";
import { glob } from "astro/loaders";
import { z } from "astro/zod";
import {
  chapterId,
  chaptersDirectory,
  examplesRoot,
  releaseEntries,
} from "./lib/gpui-docs.mjs";

const chapters = glob({
  base: chaptersDirectory,
  pattern: ["**/*.md", "!SUMMARY.md"],
  generateId: ({ entry }) => chapterId(entry),
});

const gpuiDocs = defineCollection({
  loader: {
    name: chapters.name,
    async load(context) {
      // Include external Markdown inputs in Astro's rendered chapter cache key.
      const examples = await readdir(examplesRoot, { recursive: true });
      const hash = createHash("sha256");
      for (const example of examples
        .filter((path) => path.endsWith(".rs"))
        .sort()) {
        const source = await readFile(join(examplesRoot, example), "utf8");
        hash.update(JSON.stringify([example, source]));
      }
      const { notes, guide } = releaseEntries();
      hash.update(notes).update(guide);
      const inputsDigest = hash.digest("hex");
      await chapters.load({
        ...context,
        generateDigest: (content) =>
          context.generateDigest([inputsDigest, content]),
      });
    },
  },
  schema: z.object({
    title: z.string().min(1),
    description: z.string().min(1),
  }),
});

export const collections = { gpuiDocs };

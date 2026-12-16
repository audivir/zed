import { getCollection, render, type CollectionEntry } from "astro:content";
import { chapterGroups } from "@/lib/docs-navigation";

export async function docsChapters() {
  const entries = await getCollection("gpuiDocs");
  const byId = new Map(entries.map((entry) => [entry.id, entry]));
  return chapterGroups
    .flatMap((group) => group.chapters)
    .map(({ id }) => {
      const entry = byId.get(id);
      if (!entry)
        throw new Error(`GPUI SUMMARY.md lists a missing chapter: ${id}`);
      return entry;
    });
}

export async function markdownResponse(entry: CollectionEntry<"gpuiDocs">) {
  const { remarkPluginFrontmatter } = await render(entry);
  const markdown: unknown = remarkPluginFrontmatter.markdown;
  if (typeof markdown !== "string")
    throw new Error(`GPUI chapter has no Markdown version: ${entry.id}`);
  return new Response(markdown, {
    headers: { "Content-Type": "text/markdown; charset=utf-8" },
  });
}

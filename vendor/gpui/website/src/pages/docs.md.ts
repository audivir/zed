import type { APIRoute } from "astro";
import { docsChapters, markdownResponse } from "@/lib/docs-markdown";
import { introductionChapter } from "@/lib/gpui-docs.mjs";

export const GET: APIRoute = async () => {
  const chapters = await docsChapters();
  const entry = chapters.find(({ id }) => id === introductionChapter.id);
  if (!entry) throw new Error("GPUI docs have no introduction chapter");
  return markdownResponse(entry);
};

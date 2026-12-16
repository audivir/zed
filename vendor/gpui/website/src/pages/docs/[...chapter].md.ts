import type { APIRoute, GetStaticPaths } from "astro";
import { docsChapters, markdownResponse } from "@/lib/docs-markdown";
import { chapterSegment } from "@/lib/gpui-docs.mjs";

export const getStaticPaths = (async () =>
  (await docsChapters()).flatMap((entry) => {
    const chapter = chapterSegment(entry.id);
    return chapter ? [{ params: { chapter }, props: { entry } }] : [];
  })) satisfies GetStaticPaths;

export const GET: APIRoute = ({ props }) => markdownResponse(props.entry);

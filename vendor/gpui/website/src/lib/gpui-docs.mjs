import { readFileSync, realpathSync } from "node:fs";
import { dirname, isAbsolute, relative, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";
import {
  readRelease,
  renderRelease,
} from "../../../script/lib/release-notes.mjs";
import { formatExampleGallery } from "./example-gallery.mjs";

export const chaptersDirectory = new URL("../../../docs/src/", import.meta.url);
export const examplesRoot = fileURLToPath(
  new URL("../../../crates/gpui/examples/", import.meta.url),
);
const chaptersRoot = fileURLToPath(chaptersDirectory);
export const releaseNotesId = "reference/release-notes";

export function releaseEntries() {
  const { notes, guide } = renderRelease(
    readRelease(resolve(chaptersRoot, "../..")),
  );
  return {
    notes: notes.slice(notes.search(/^## Unreleased$/m)),
    guide: guide.replace(/^---\n[\s\S]*?\n---\n/, ""),
  };
}

const communityPage = fileURLToPath(
  new URL("../markdown/community.md", import.meta.url),
);

const rustIncludePattern =
  /^([ \t]*)\{\{#include ([^\s:]+\.rs):(\d+):(\d+)\}\}[ \t]*$/gm;

export const introductionChapter = { id: "quick-start", title: "Introduction" };

export function chapterId(path) {
  return path.replace(/\.md$/, "");
}

export function chapterSegment(id) {
  return id === introductionChapter.id || id === "introduction"
    ? undefined
    : id;
}

export function chapterHref(id) {
  const segment = chapterSegment(id);
  return segment ? `/docs/${segment}/` : "/docs/";
}

export function parseSummary(markdown) {
  const groups = [{ title: "", chapters: [] }];
  for (const line of markdown.split(/\r?\n/)) {
    const group = /^# (.+)$/.exec(line);
    if (group && group[1] !== "Summary") {
      groups.push({ title: group[1], chapters: [] });
    }

    const chapter = /^(?:- )?\[([^\]]+)\]\(\.\/([^)]+\.md)\)$/.exec(line);
    if (chapter) {
      groups.at(-1).chapters.push({
        title: chapter[1],
        id: chapterId(chapter[2]),
      });
    }
  }
  return groups.filter((group) => group.chapters.length > 0);
}

function inside(root, path) {
  const difference = relative(root, path);
  return (
    difference !== ".." &&
    !difference.startsWith(`..${sep}`) &&
    !isAbsolute(difference)
  );
}

function resolveExamplePath(chapter, path) {
  const target = resolve(dirname(chapter), path);
  if (
    isAbsolute(path) ||
    !inside(examplesRoot, target) ||
    !inside(examplesRoot, realpathSync(target))
  ) {
    throw new Error(`GPUI snippet is outside the examples directory: ${path}`);
  }
  return target;
}

function expandRustIncludes(code, chapterPath) {
  return code.replace(rustIncludePattern, (_, indent, path, first, last) => {
    const target = resolveExamplePath(chapterPath, path);
    const lines = readFileSync(target, "utf8").split(/\r?\n/);
    const start = Number(first);
    const end = Number(last);
    if (start < 1 || end < start || end > lines.length) {
      throw new Error(`Invalid GPUI snippet range: ${path}:${first}:${last}`);
    }
    return lines
      .slice(start - 1, end)
      .map((line) => (line ? `${indent}${line}` : ""))
      .join("\n");
  });
}

export function chapterMarkdownHref(id) {
  const segment = chapterSegment(id);
  return segment ? `/docs/${segment}.md` : "/docs.md";
}

const chapterLinkPattern = /\]\(((?!\/|[\w+.-]+:)[^)#\s]+\.md)(#[^)\s]*)?\)/g;

// Built here because the chapter paths only resolve in the Astro config.
function chapterMarkdown(chapterPath, body) {
  const isIntroduction =
    chapterPath === resolve(chaptersRoot, `${introductionChapter.id}.md`);
  let fence;
  let renamedTitle = false;
  const lines = body.split(/\r?\n/).map((line) => {
    const marker = /^[ \t]*(`{3,}|~{3,})/.exec(line)?.[1];
    if (fence) {
      if (marker?.[0] === fence[0] && marker.length >= fence.length) {
        fence = undefined;
      }
      return line;
    }
    if (marker) {
      fence = marker;
      return line;
    }

    if (isIntroduction && !renamedTitle && /^# /.test(line)) {
      renamedTitle = true;
      return `# ${introductionChapter.title}`;
    }
    return line
      .replace(/^(#{1,6} .*?)\s+\{#[\w-]+\}\s*$/, "$1")
      .replace(chapterLinkPattern, (link, path, hash = "") => {
        const target = resolve(dirname(chapterPath), path);
        if (!inside(chaptersRoot, target)) return link;
        const id = chapterId(
          relative(chaptersRoot, target).split(sep).join("/"),
        );
        return `](${chapterMarkdownHref(id)}${hash})`;
      });
  });
  return `${expandRustIncludes(lines.join("\n"), chapterPath).trim()}\n`;
}

// Translate only the mdBook conventions used by the imported chapters.
export function remarkGpuiDocs() {
  return (tree, file) => {
    if (
      !file.path ||
      (!inside(chaptersRoot, file.path) && file.path !== communityPage)
    )
      return;

    if (inside(chaptersRoot, file.path)) {
      let body = String(file.value).replace(
        /^---\r?\n[\s\S]*?\r?\n---\r?\n/,
        "",
      );
      if (file.path === resolve(chaptersRoot, `${releaseNotesId}.md`)) {
        const entries = releaseEntries().notes;
        tree.children.push(...this.parse(entries).children);
        body += `\n${entries}`;
      } else if (
        file.path === resolve(chaptersRoot, "reference/migrations.md")
      ) {
        body = releaseEntries().guide;
        tree.children = this.parse(body).children;
      }
      file.data.astro ??= {};
      file.data.astro.frontmatter ??= {};
      file.data.astro.frontmatter.markdown = chapterMarkdown(file.path, body);
    }

    if (file.path === resolve(chaptersRoot, `${introductionChapter.id}.md`)) {
      const heading = tree.children.find(
        (node) => node.type === "heading" && node.depth === 1,
      );
      if (heading) {
        heading.children = [{ type: "text", value: introductionChapter.title }];
      }
    }

    const pending = [tree];
    while (pending.length > 0) {
      const node = pending.pop();
      if (node.type === "heading") {
        const last = node.children.at(-1);
        const anchor =
          last?.type === "text" && /\s+\{#([\w-]+)\}$/.exec(last.value);
        if (anchor) {
          last.value = last.value.slice(0, anchor.index);
          node.data ??= {};
          node.data.hProperties = { ...node.data.hProperties, id: anchor[1] };
        }
      } else if (node.type === "link" || node.type === "definition") {
        // GitHub releases need absolute links; previews should stay on this build.
        node.url = node.url.replace(/^https:\/\/gpui\.rs\/docs\//, "/docs/");
        const link = /^((?!\/|[\w+.-]+:)[^#]+\.md)(#.*)?$/.exec(node.url);
        if (link) {
          const target = resolve(dirname(file.path), link[1]);
          if (inside(chaptersRoot, target)) {
            const id = chapterId(
              relative(chaptersRoot, target).split(sep).join("/"),
            );
            node.url = `${chapterHref(id)}${link[2] ?? ""}`;
          }
        }
      } else if (node.type === "code") {
        node.value = expandRustIncludes(node.value, file.path);
      }
      if (node.children) pending.push(...node.children);
    }

    if (file.path === resolve(chaptersRoot, "examples.md")) {
      formatExampleGallery(tree);
    }
  };
}

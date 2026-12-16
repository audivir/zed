import assert from "node:assert/strict";
import { readFile, readdir } from "node:fs/promises";
import { test } from "node:test";
import { releaseEntries } from "../src/lib/gpui-docs.mjs";

test("builds the GPUI book with working chapter links, anchors, snippets and images", async () => {
  const dist = new URL("../dist/", import.meta.url);
  const pages = new Map();

  async function page(href) {
    if (!pages.has(href)) {
      pages.set(
        href,
        await readFile(new URL(`.${href}index.html`, dist), "utf8"),
      );
    }
    return pages.get(href);
  }

  const index = await page("/docs/");
  const chapters = new Set(
    Array.from(
      index.matchAll(/href="(\/docs\/[^"#]*\/)"/g),
      ([, href]) => href,
    ),
  );
  const sources = await readdir(new URL("../../docs/src/", import.meta.url), {
    recursive: true,
  });
  assert.equal(
    chapters.size + 1,
    sources.filter(
      (path) =>
        path.endsWith(".md") &&
        path !== "SUMMARY.md" &&
        path !== "introduction.md",
    ).length,
  );

  for (const href of ["/docs/", ...chapters]) {
    const html = await page(href);
    assert.ok(
      !/\{\{#include|\{#[\w-]+\}/.test(html),
      `${href} has raw directives`,
    );
    assert.ok(
      !/href="(?:\.\/|\.\.\/)[^"]+\.md(?:#[^"]*)?"/.test(html),
      `${href} has an unconverted chapter link`,
    );
    for (const [, link] of html.matchAll(/href="(\/docs\/[^"]*|#[^"]+)"/g)) {
      const [target, anchor] = link.split("#");
      const destination = await page(target || href);
      if (anchor) {
        assert.ok(destination.includes(`id="${anchor}"`), `${href} → ${link}`);
      }
    }
  }

  assert.ok(chapters.has("/docs/concepts/focus/"));
  assert.match(
    await page("/docs/concepts/focus/"),
    /href="https:\/\/github\.com\/zed-industries\/gpui\/blob\/main\/docs\/src\/concepts\/focus\.md"/,
  );

  const entities = await page("/docs/concepts/entities/");
  assert.ok(
    /<h2 id="weak-entity"><a href="#weak-entity" class="heading-permalink">Break reference cycles with <code>WeakEntity<\/code><\/a><\/h2>/.test(
      entities,
    ),
    "the heading links to its existing custom anchor",
  );
  const code = entities
    .match(/<pre[\s\S]+?<\/pre>/)?.[0]
    .replace(/<[^>]+>/g, "");
  assert.ok(
    code?.includes("subscriber.count += event.increment * 2;"),
    "Entities renders the referenced Rust snippet",
  );
  assert.ok(
    /<h1 id="introduction"><a[^>]*>Introduction<\/a><\/h1>/.test(index),
    "Introduction is the tutorial heading",
  );
  assert.ok(
    index.includes('id="create-a-project"'),
    "Introduction starts the tutorial",
  );
  const [, image] = index.match(/<img[^>]+src="(\/[^"]+)"/) ?? [];
  assert.ok(image, "Introduction renders the tutorial screenshot");
  assert.ok((await readFile(new URL(`.${image}`, dist))).length > 0);
  for (const href of ["/get-started/", "/docs/quick-start/"]) {
    assert.match(
      await page(href),
      /<meta[^>]+http-equiv="refresh"[^>]+url=\/docs\//i,
    );
  }
});

test("publishes release entries without contributor instructions", async () => {
  const { notes: entries, guide } = releaseEntries();
  const base = new URL("../dist/docs/reference/", import.meta.url);
  const markdown = await readFile(new URL("release-notes.md", base), "utf8");
  const html = await readFile(
    new URL("release-notes/index.html", base),
    "utf8",
  );
  const migrations = await readFile(
    new URL("migrations/index.html", base),
    "utf8",
  );
  const migrationMarkdown = await readFile(
    new URL("migrations.md", base),
    "utf8",
  );
  assert.ok(markdown.endsWith(entries.trimEnd() + "\n"));
  assert.doesNotMatch(markdown + html, /Adding an entry/);
  assert.match(html, /id="unreleased"/);
  assert.match(
    html,
    /href="https:\/\/github\.com\/zed-industries\/gpui\/blob\/main\/RELEASE_NOTES\.md"/,
  );
  for (const [, anchor] of entries.matchAll(
    /https:\/\/gpui\.rs\/docs\/reference\/migrations\/#([\w-]+)/g,
  )) {
    assert.ok(html.includes(`href="/docs/reference/migrations/#${anchor}"`));
    assert.ok(migrations.includes(`id="${anchor}"`));
    const heading = guide
      .split("\n")
      .find((line) => line.endsWith(` {#${anchor}}`));
    assert.ok(migrationMarkdown.includes(heading.split(" {#")[0]));
  }
});

test("lists the introductory pages under Getting Started", async () => {
  const dist = new URL("../dist/", import.meta.url);
  const links = [
    "/docs/examples/",
    "/docs/reference/versioning/",
    "/docs/contributing/",
    "/community/",
  ];
  const chapter = await readFile(new URL("docs/index.html", dist), "utf8");
  const gettingStarted = chapter.match(
    /Getting Started\s*<\/p>\s*<ul[^>]*>(.*?)<\/ul>/s,
  )?.[1];
  assert.ok(gettingStarted, "Getting Started has a chapter list");
  assert.doesNotMatch(chapter, /<nav aria-label="Docs guides"/);

  for (const href of links) {
    assert.ok(
      gettingStarted.includes(`href="${href}"`),
      `Getting Started links to ${href}`,
    );
    const html = await readFile(new URL(`.${href}index.html`, dist), "utf8");
    assert.ok(html.includes(`href="${href}" aria-current="page"`));
    assert.match(html, /<nav aria-label="Chapters"/);
    assert.match(html, /<dialog[^>]+aria-labelledby="docs-search-title"/);
    assert.doesNotMatch(html, /<nav aria-label="Site"/);
  }
});

test("keeps the filterable example catalog and docs in one gallery", async () => {
  const dist = new URL("../dist/", import.meta.url);
  const html = await readFile(
    new URL("docs/examples/index.html", dist),
    "utf8",
  );
  assert.ok(html.includes('type="search"') && html.includes("Search examples"));
  assert.ok(html.includes('id="browser-gallery"'));
  assert.ok(html.includes('id="drawing"') && html.includes('id="windows"'));
  assert.equal((html.match(/data-example="hello_world"/g) ?? []).length, 1);
  assert.match(
    html,
    /href="https:\/\/github\.com\/zed-industries\/gpui\/blob\/main\/crates\/gpui\/examples\/hello_world\.rs"/,
  );
  assert.ok(html.includes('href="/examples/patterns/"'));
  const old = await readFile(new URL("examples/index.html", dist), "utf8");
  assert.match(
    old,
    /<meta[^>]+http-equiv="refresh"[^>]+url=\/docs\/examples\//i,
  );
});

test("builds the keyboard search dialog and a search index for book chapters", async () => {
  const dist = new URL("../dist/", import.meta.url);
  const chapter = await readFile(new URL("docs/index.html", dist), "utf8");
  const homepage = await readFile(new URL("index.html", dist), "utf8");
  assert.match(chapter, /<dialog[^>]+aria-labelledby="docs-search-title"/);
  assert.match(chapter, /<article[^>]+data-pagefind-body/);
  assert.doesNotMatch(homepage, /docs-search-title|data-pagefind-body/);
  const index = JSON.parse(
    await readFile(new URL("pagefind/pagefind-entry.json", dist), "utf8"),
  );
  const docs = new URL("docs/", dist);
  const pages = await readdir(docs, { recursive: true });
  const rendered = await Promise.all(
    pages
      .filter((path) => path.endsWith("index.html"))
      .map((path) => readFile(new URL(path, docs), "utf8")),
  );
  const community = await readFile(
    new URL("community/index.html", dist),
    "utf8",
  );
  assert.match(community, /<article[^>]+data-pagefind-body/);
  assert.match(
    community,
    /<h2 id="talks-title"><a href="#talks-title" class="heading-permalink">Talks and podcasts<\/a><\/h2>/,
  );
  assert.equal(
    index.languages.en.page_count,
    rendered.filter((html) => /<article[^>]+data-pagefind-body/.test(html))
      .length + 1,
  );
});

test("shares one social card with page-specific metadata across the docs", async () => {
  const dist = new URL("../dist/", import.meta.url);
  const docs = await readdir(new URL("docs/", dist), { recursive: true });
  const paths = [
    "index.html",
    "community/index.html",
    ...docs
      .filter((path) => path.endsWith("index.html"))
      .map((path) => `docs/${path}`),
  ];
  const image = "https://gpui.rs/og.png";
  const png = await readFile(new URL("og.png", dist));
  assert.deepEqual(
    [png.readUInt32BE(16), png.readUInt32BE(20)],
    [1200, 630],
    "the published image matches the advertised dimensions",
  );

  for (const path of paths) {
    const html = await readFile(new URL(path, dist), "utf8");
    if (/<meta[^>]+http-equiv="refresh"/i.test(html)) continue;
    const head = html.split("</head>", 1)[0];
    const meta = new Map(
      Array.from(
        head.matchAll(/<meta (?:name|property)="([^"]+)" content="([^"]*)"/g),
        ([, name, content]) => [name, content],
      ),
    );
    const title = head.match(/<title>(.*?)<\/title>/)?.[1];
    const description = meta.get("description");
    assert.ok(title && description, `${path} has a title and description`);
    assert.equal(meta.get("og:title"), title, path);
    assert.equal(meta.get("og:description"), description, path);
    assert.equal(
      meta.get("og:url"),
      `https://gpui.rs/${path.replace(/index\.html$/, "")}`,
      path,
    );
    assert.equal(meta.get("og:image"), image, path);
    assert.equal(meta.get("og:image:width"), "1200", path);
    assert.equal(meta.get("og:image:height"), "630", path);
    assert.equal(meta.get("twitter:card"), "summary_large_image", path);
    assert.equal(meta.get("twitter:image"), image, path);
  }
});

test("serves every docs page as Markdown at its URL plus .md", async () => {
  const dist = new URL("../dist/", import.meta.url);
  const docs = await readdir(new URL("docs/", dist), { recursive: true });
  const pages = docs
    .filter((path) => path.endsWith("index.html"))
    .map((path) => `/docs/${path.replace(/index\.html$/, "")}`);
  const headers = await readFile(new URL("_headers", dist), "utf8");

  for (const href of pages) {
    const html = await readFile(new URL(`.${href}index.html`, dist), "utf8");
    if (/<meta[^>]+http-equiv="refresh"/i.test(html)) continue;
    const path = `${href.replace(/\/$/, "")}.md`;
    const markdown = await readFile(new URL(`.${path}`, dist), "utf8");
    assert.match(markdown, /^# \S/, `${path} starts with its title`);
    assert.doesNotMatch(markdown, /^---$/m, `${path} has no front matter`);
    assert.ok(
      !/\{\{#include|\{#[\w-]+\}/.test(markdown),
      `${path} has raw directives`,
    );
    for (const [, link] of markdown.matchAll(
      /\]\((\/[^)#\s]*)(?:#[^)]*)?\)/g,
    )) {
      assert.match(link, /^\/docs(?:\/.+)?\.md$/, `${path} → ${link}`);
      await readFile(new URL(`.${link}`, dist));
    }
    assert.ok(
      headers.includes(
        `${path}\n  ! Content-Type\n  Content-Type: text/markdown; charset=utf-8\n`,
      ),
      `${path} is served as UTF-8 Markdown`,
    );
  }

  const introduction = await readFile(new URL("docs.md", dist), "utf8");
  assert.match(introduction, /^# Introduction\n/);
  assert.ok(
    introduction.includes(
      "[system dependencies for your OS](/docs/installation.md#system-dependencies)",
    ),
  );
  const entities = await readFile(
    new URL("docs/concepts/entities.md", dist),
    "utf8",
  );
  assert.ok(entities.includes("subscriber.count += event.increment * 2;"));
  assert.ok(entities.includes("## Break reference cycles with `WeakEntity`\n"));
});

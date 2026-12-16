import { appendFile, readdir } from "node:fs/promises";
import { fileURLToPath } from "node:url";

// Cloudflare doesn't document `.md` content types or mid-path splats.
export function markdownHeaders() {
  return {
    name: "gpui-markdown-headers",
    hooks: {
      "astro:build:done": async ({ dir }) => {
        const root = fileURLToPath(dir);
        const files = (await readdir(root, { recursive: true }))
          .map((path) => path.split("\\").join("/"))
          .filter((path) => path.endsWith(".md"))
          .sort();
        const rules = files.map(
          (path) =>
            `/${path}\n  ! Content-Type\n  Content-Type: text/markdown; charset=utf-8\n`,
        );
        await appendFile(new URL("_headers", dir), `\n${rules.join("\n")}`);
      },
    },
  };
}

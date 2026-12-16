#!/usr/bin/env bash
# Builds the Visual workflow's GitHub Pages site.
#
#   visual-site.sh DIR
#
# Copies the pages in crates/gpui_visual_tests/site into DIR and downloads what they show into
# DIR/data, from the scheduled and manually started Visual runs on main:
#
#   data/latest/      the images of the newest run that has any
#   data/baseline/    the newest `visual-baseline` artifact
#   data/runs/RUN/    each run's `visual-report` artifact, newest first. Once the site holds
#                     IMAGE_BUDGET_MB of images, older runs keep only their report.json.
#   data/index.json   what the site holds, and a summary of each run
#   data/comparisons.json  per-file pixel delta histograms for latest and baseline images
#
# Needs GH_TOKEN with `actions: read`, GITHUB_REPOSITORY, jq and Python with Pillow
# (see visual-site-requirements.txt).
set -euo pipefail

scripts=$(dirname "${BASH_SOURCE[0]}")
# shellcheck source=SCRIPTDIR/visual-artifacts.sh
source "$scripts/visual-artifacts.sh"

# GitHub Pages sites may be up to 1 GB.
budget=$((${IMAGE_BUDGET_MB:-600} * 1024 * 1024))

dir=${1:?usage: $0 DIR}
pages=crates/gpui_visual_tests/site
mkdir -p "$dir/data/runs"
cp "$pages"/* "$dir"/

bytes() {
  du -sb "$1" | cut -f1
}

# The render sets below $1, as {"<os>": "<directory relative to the site>"}.
render_sets() {
  local manifest
  find "$1" -name manifest.json | sort | while read -r manifest; do
    jq -n --arg os "$(jq -r .platform.os "$manifest")" --arg path "${manifest#"$dir"/}" \
      '{($os): ($path | rtrimstr("/manifest.json"))}'
  done | jq -s 'add // {}'
}

# Downloads the artifacts of the newest run in $runs that has one matching the jq regex $1 into
# data/$2, and prints {"run": ..., "sets": ...}, or null if no run has one.
newest() {
  local pattern=$1 target=$dir/data/$2 run names name
  for run in $(jq -r '.[].id' <<< "$runs"); do
    names=$(live_artifacts "$run" "$pattern")
    [[ -z "$names" ]] && continue
    mkdir -p "$target"
    for name in $names; do
      gh run download "$run" --repo "$GITHUB_REPOSITORY" --name "$name" --dir "$target/$name"
    done
    jq -n --argjson run "$run" --argjson sets "$(render_sets "$target")" '{run: $run, sets: $sets}'
    return
  done
  echo null
}

runs=$(trusted_runs 60)
latest=$(newest '^visual-scenes-' latest)
baseline=$(newest '^visual-baseline$' baseline)
used=$(bytes "$dir/data")

entries=()
while read -r run; do
  id=$(jq -r .id <<< "$run")
  report=null
  images=false
  summary=null
  if [[ -n "$(live_artifacts "$id" '^visual-report$')" ]]; then
    target=$dir/data/runs/$id
    gh run download "$id" --repo "$GITHUB_REPOSITORY" --name visual-report --dir "$target"
    size=$(bytes "$target")
    if (( used + size <= budget )); then
      used=$((used + size))
      images=true
    else
      find "$target" -type f ! -name report.json -delete
      find "$target" -mindepth 1 -type d -empty -delete
    fi
    report="\"data/runs/$id/report.json\""
    # Reports from before findings said whether they fail have no counts.
    summary=$(jq '{
      failures: (if all(.findings[]; has("failure")) then [.findings[] | select(.failure)] | length else null end),
      notices: (if all(.findings[]; has("failure")) then [.findings[] | select(.failure | not)] | length else null end),
      platform_pairs: [(.platform_pairs // [])[] | select(.images | length > 0)
        | {platforms, mean_share: ([.images[].current] | add / length)}]
    }' "$target/report.json")
  fi
  entries+=("$(jq --argjson report "$report" --argjson images "$images" --argjson summary "$summary" \
    '. + {report: $report, images: $images, summary: $summary}' <<< "$run")")
done < <(jq -c '.[]' <<< "$runs")

printf '%s\n' "${entries[@]}" | jq -s \
  --arg generated_at "$(date -u +%Y-%m-%dT%H:%M:%SZ)" \
  --arg repository "$GITHUB_REPOSITORY" \
  --argjson latest "$latest" \
  --argjson baseline "$baseline" \
  '{generated_at: $generated_at, repository: $repository, latest: $latest, baseline: $baseline, runs: .}' \
  > "$dir/data/index.json"

python3 "$scripts/visual-comparisons.py" "$dir"

echo "The site holds $((used / 1024 / 1024)) MB of images from $(jq length <<< "$runs") runs."

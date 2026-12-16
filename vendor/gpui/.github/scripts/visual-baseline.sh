#!/usr/bin/env bash
# Fetches the baseline images for the Visual workflow.
#
#   visual-baseline.sh latest DIR    Downloads the newest `visual-baseline` artifact of an earlier
#                                    Visual run on main into DIR. If every one has expired, downloads
#                                    the images of the newest run that passed instead: they matched
#                                    the baseline of their day. Leaves DIR empty if there is neither.
#   visual-baseline.sh promote RUN DIR
#                                    Downloads the images Visual run RUN rendered into DIR, after
#                                    checking that RUN is a Visual run on main.
#
# Needs GH_TOKEN with `actions: read`, GITHUB_REPOSITORY and GITHUB_RUN_ID.
set -euo pipefail

# shellcheck source=SCRIPTDIR/visual-artifacts.sh
source "$(dirname "${BASH_SOURCE[0]}")/visual-artifacts.sh"

latest() {
  local dir=$1 runs run conclusion
  mkdir -p "$dir"
  # Newest first, as "ID conclusion" lines. Runs still in progress, such as this one, have no
  # conclusion yet.
  runs=$(trusted_runs 50 | jq -r '.[] | "\(.id) \(.conclusion)"')

  while read -r run _; do
    [[ -z "$run" || "$run" == "$GITHUB_RUN_ID" ]] && continue
    if [[ -n "$(live_artifacts "$run" '^visual-baseline$')" ]]; then
      echo "Using the baseline from run $run."
      gh run download "$run" --repo "$GITHUB_REPOSITORY" --name visual-baseline --dir "$dir"
      return
    fi
  done <<< "$runs"

  while read -r run conclusion; do
    [[ -z "$run" || "$run" == "$GITHUB_RUN_ID" || "$conclusion" != success ]] && continue
    if [[ -n "$(live_artifacts "$run" '^visual-scenes-')" ]]; then
      echo "::notice::Every baseline has expired, so the images of run $run, which passed, become the baseline."
      gh run download "$run" --repo "$GITHUB_REPOSITORY" --pattern 'visual-scenes-*' --dir "$dir"
      return
    fi
  done <<< "$runs"

  echo "::notice::No baseline is available for comparison."
}

promote() {
  local run=$1 dir=$2
  [[ "$run" =~ ^[0-9]+$ ]] || die "promote_run must be a run ID, not '$run'."
  is_trusted_run "$run" || die "Run $run is not a scheduled or manually started Visual run on main."
  mkdir -p "$dir"
  gh run download "$run" --repo "$GITHUB_REPOSITORY" --pattern 'visual-scenes-*' --dir "$dir"
  local count
  count=$(find "$dir" -name manifest.json | wc -l)
  [[ "$count" -gt 0 ]] || die "Run $run has no rendered images; they may have expired."
  echo "Promoting the images of run $run from $count platforms."
}

case "${1:-}" in
  latest) latest "${2:?DIR is required}" ;;
  promote) promote "${2:?RUN is required}" "${3:?DIR is required}" ;;
  *) die "usage: $0 latest DIR | promote RUN DIR" ;;
esac

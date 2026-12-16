# shellcheck shell=bash
# Helpers for the scripts that read the Visual workflow's artifacts. Source this file.
#
# Only scheduled and manually started runs on main count: those always run the workflow as it is
# on main, so their artifacts can't come from a pull request's changes.
#
# Needs GH_TOKEN with `actions: read` and GITHUB_REPOSITORY.

visual_workflow=visual.yml

die() {
  echo "::error::$*" >&2
  exit 1
}

# Succeeds if run $1 is a scheduled or manually started run of the Visual workflow on main.
is_trusted_run() {
  local details
  details=$(gh api "repos/$GITHUB_REPOSITORY/actions/runs/$1" \
    --jq '[.path, .head_branch, .event] | join(" ")')
  case "$details" in
    ".github/workflows/$visual_workflow main schedule" | ".github/workflows/$visual_workflow main workflow_dispatch") return 0 ;;
    *) return 1 ;;
  esac
}

# The newest $1 scheduled and manually started Visual runs on main, newest first, as a JSON array
# of objects with `id`, `created_at`, `head_sha`, `event`, `conclusion` and `url`. Runs still in
# progress have a null `conclusion`.
trusted_runs() {
  gh api "repos/$GITHUB_REPOSITORY/actions/workflows/$visual_workflow/runs?branch=main&per_page=$1" \
    --jq '[.workflow_runs[] | select(.event == "schedule" or .event == "workflow_dispatch")
      | {id, created_at, head_sha, event, conclusion, url: .html_url}]'
}

# The live artifacts of run $1 whose names match the jq regex $2, one per line.
live_artifacts() {
  gh api "repos/$GITHUB_REPOSITORY/actions/runs/$1/artifacts" \
    --jq ".artifacts[] | select((.name | test(\"$2\")) and (.expired | not)) | .name"
}

#!/usr/bin/env bash
# Print the Cargo package arguments for the tests of the given crates.
#
# Takes crate directories under `crates/`, as `ci-changes.sh` reports them in
# `test_crates`, and selects those crates and every workspace crate that
# depends on them through normal or build dependencies. The merge queue
# also tests direct dev-dependents of those crates: dev-dependencies affect
# tests but do not propagate to consumers. Without arguments, or when no
# directory names a workspace crate, selects the whole workspace.
#
# `gpui_visual_tests` is never selected: its tests render every scene, which
# is slow, so only the daily Visual workflow runs them.
set -euo pipefail

workspace="--workspace --exclude gpui_visual_tests"

if (($# == 0)); then
    echo "$workspace"
    exit
fi

packages=$(cargo metadata --locked --no-deps --format-version 1 |
    jq -r --args '
        [.packages[] | {
            name,
            dir: (.manifest_path | [splits("[/\\\\]")] | .[-2]),
            deps: [.dependencies[] | select(.kind != "dev") | .name],
            dev: [.dependencies[] | select(.kind == "dev") | .name],
        }] as $packages
        | def dependents($names):
            ($names + [$packages[] | select(any(.deps[]; IN($names[]))) | .name] | unique) as $next
            | if $next == $names then $names else dependents($next) end;
        dependents([$packages[] | select(IN(.dir; $ARGS.positional[])) | .name] | unique)
        | if env.GITHUB_EVENT_NAME == "merge_group" then
            . as $affected
            | (. + [$packages[] | select(any(.dev[]; IN($affected[]))) | .name] | unique)
          else . end
        | map(select(. != "gpui_visual_tests") | "-p \(.)")
        | join(" ")
    ' "$@")
# Crates that no longer exist, such as a deleted crate, select nothing.
echo "${packages:-$workspace}"

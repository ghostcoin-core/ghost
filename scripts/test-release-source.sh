#!/usr/bin/env bash
# Local fixtures for the revision named by verify-release.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
work=$(CDPATH='' cd -- "$work" && pwd -P)
repo="$work/local checkout"
mkdir -p "$repo/scripts"
cp scripts/{verify-release,stage-release-source}.sh "$repo/scripts/"
stage="$repo/scripts/stage-release-source.sh"
export GIT_AUTHOR_NAME=GhostcoinHQ GIT_COMMITTER_NAME=GhostcoinHQ
export GIT_AUTHOR_EMAIL=hello@ghostcoin.com GIT_COMMITTER_EMAIL=hello@ghostcoin.com
git init -q "$repo"
[[ "$("$stage" "$work/unborn")" == "working tree (no verified revision)" ]]
[[ ! -e "$work/unborn" ]]

echo first > "$repo/inputs"
git -C "$repo" add scripts inputs
git -C "$repo" commit -qm 'First verification fixture'
first=$(git -C "$repo" rev-parse HEAD)
[[ "$("$stage" "$work/frozen")" == "$first" ]]
[[ -x "$work/frozen/scripts/verify-release.sh" ]]
echo second > "$repo/inputs"
[[ "$("$stage" "$work/dirty")" == "working tree (uncommitted changes, base $first)" ]]
[[ ! -e "$work/dirty" ]]
git -C "$repo" add inputs
[[ "$("$stage" "$work/index")" == "working tree (uncommitted changes, base $first)" ]]
[[ ! -e "$work/index" ]]
git -C "$repo" commit -qm 'Second verification fixture'
second=$(git -C "$repo" rev-parse HEAD)
[[ "$first" != "$second" ]]
[[ "$("$stage" "$work/latest")" == "$second" ]]
[[ "$(<"$work/frozen/inputs")" == first && "$(<"$work/latest/inputs")" == second ]]
if "$stage" "$work/frozen" 2>/dev/null; then
  echo "overwrote an existing verification snapshot" >&2
  exit 1
fi

git -C "$repo" worktree add -q --detach "$work/linked" "$first"
[[ "$("$work/linked/scripts/stage-release-source.sh" "$work/link-copy")" == "$first" ]]
[[ "$(<"$work/link-copy/inputs")" == first ]]

# An unpacked copy inside a checkout has no revision of its own.
mkdir "$repo/unpacked"
cp -R "$repo/scripts" "$repo/unpacked/"
[[ "$("$repo/unpacked/scripts/stage-release-source.sh" "$work/nested")" == non-git-checkout ]]
[[ ! -e "$work/nested" ]]
[[ "$("$stage" "$work/extra")" == "working tree (uncommitted changes, base $second)" ]]
[[ ! -e "$work/extra" ]]
echo "Release source staging passed for pinned, moving, dirty, linked and unpacked trees."

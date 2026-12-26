#!/usr/bin/env bash
# Print the source label. For a clean checkout, also export a private copy
# of that exact commit at the caller's fresh destination.
set -euo pipefail

if (( $# != 1 )) || [[ -e $1 || -L $1 ]]; then
  echo "usage: stage-release-source.sh <new-directory>" >&2
  exit 2
fi
dest=$1
if [[ "$dest" != /* ]]; then dest="$PWD/$dest"; fi
root=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
cd "$root"

# A source archive may be inside an unrelated checkout. Never attribute
# the verification to a containing repository's revision.
if ! top=$(git rev-parse --show-toplevel 2>/dev/null) || [[ "$top" != "$root" ]]; then
  echo 'non-git-checkout'
elif ! rev=$(git rev-parse --verify HEAD 2>/dev/null); then
  echo 'working tree (no verified revision)'
elif ! state=$(git status --porcelain --untracked-files=normal 2>/dev/null); then
  echo 'working tree (status unknown)'
elif [[ -n $state ]]; then
  echo "working tree (uncommitted changes, base $rev)"
else
  mkdir -- "$dest"
  git archive --format=tar "$rev" | tar -xf - -C "$dest"
  for driver in scripts/verify-release.sh scripts/stage-release-source.sh; do
    if ! cmp -s -- "$driver" "$dest/$driver"; then
      echo "verify-release: $driver changed while staging $rev" >&2
      exit 1
    fi
  done
  printf '%s\n' "$rev"
fi

#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
export GIT_EDITOR=editor GIT_CONFIG_COUNT=2
export GIT_CONFIG_KEY_0=commit.cleanup GIT_CONFIG_VALUE_0=strip
export GIT_CONFIG_KEY_1=core.commentChar GIT_CONFIG_VALUE_1='#'

cut='# ------------------------ >8 ------------------------'
fixture="# Ne modifiez pas et ne supprimez pas la ligne ci-dessus.
# Tout ce qui suit sera ignoré."
gettext() {
  [[ $1 == -d && $2 == git ]] || return 1
  printf '%s\n' "${fixture//# /}"
}
export fixture
export -f gettext
patch='diff --git a/sample b/sample
 Co-authored-by: Example'

check_rejected() {
  local output
  if output=$(.githooks/commit-msg /dev/stdin <<<"$1" 2>&1) ||
     [[ $output != *"carries a co-author trailer"* ]]; then
    printf 'Expected trailer rejection, got %s\n' "$output" >&2
    exit 1
  fi
}

.githooks/commit-msg /dev/stdin <<<"Update sample
$cut
$fixture
$patch"

check_rejected "Update sample
$cut
Co-authored-by: Example"
check_rejected "Update sample
$cut
# Manual note
# Another note
diff --git a/sample b/sample
Co-authored-by: Example"
check_rejected "Update sample
$cut
$fixture
Co-authored-by: Example
$patch"

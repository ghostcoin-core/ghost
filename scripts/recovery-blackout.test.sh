#!/usr/bin/env bash
# Exercise setup and teardown offline. The first build always fails.
set -euo pipefail
fixture="$(mktemp -d)"
fixture="$(cd "$fixture" && pwd)"
trap 'rm -rf -- "$fixture"' EXIT
mkdir -p "$fixture"/{scripts,webapp/scripts,bin,work}
cp "$(dirname "$0")/recovery-blackout.sh" "$fixture/scripts/"
cd "$fixture"
echo untouched >work/results.json
printf '#!/bin/sh\necho 1000\n' >bin/id
chmod +x bin/id
printf '#!/bin/sh\nexit 0\n' >bin/sudo
chmod +x bin/sudo
for tool in git go node nft ip setpriv sha256sum getent rustup timeout; do
  ln -s id "bin/$tool"
done
cat >webapp/scripts/build-node.sh <<'BUILD'
#!/usr/bin/env bash
echo "$GHOST_NODE_DIR" >built
mkdir "$GHOST_NODE_DIR"
exit 42
BUILD
chmod +x webapp/scripts/build-node.sh
export PATH="$fixture/bin:$PATH" GHOST_RECOVERY_WORK="$fixture/work" GHOST_RECOVERY_KEEP=0
unset GHOST_RECOVERY_TREE_LEAVES GHOST_RECOVERY_TREE_DEPTH

expect_exit() {
  local status=0
  scripts/recovery-blackout.sh || status=$?
  [[ "$status" == "$1" ]]
}

GHOST_RECOVERY_TREE_LEAVES=32768 expect_exit 2
GHOST_RECOVERY_TREE_DEPTH=32 expect_exit 2
[[ ! -e built ]]
expect_exit 42
[[ "$(cat work/results.json)" == untouched ]]
[[ ! -e "$(dirname "$(cat built)")" ]]
GHOST_RECOVERY_TREE_LEAVES=16384 GHOST_RECOVERY_TREE_DEPTH=14 GHOST_RECOVERY_KEEP=1 expect_exit 42
[[ -d "$(cat built)" && "$(cat built)" == "$fixture/work/"*/node-a ]]
GHOST_RECOVERY_WORK="$fixture/new" expect_exit 42
[[ ! -e new ]]

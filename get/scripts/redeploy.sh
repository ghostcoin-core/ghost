#!/usr/bin/env bash
# Publish only the locally approved verification guide. The version in
# the refusal message is checked against the signed node release. Release
# code is never served from these endpoints.
#
# Usage:
#   redeploy.sh           redeploy when the live installer's pinned tag differs
#                         from the latest ghost-node release tag, or the last
#                         get/ commit on ghost main differs from the deployed
#                         get/ commit
#   redeploy.sh --check   change nothing and write nothing; exit 0 only when
#                         the live installer pins the latest release tag and
#                         the deployed get/ commit matches main
#   redeploy.sh --force   build and deploy even when nothing changed
#   redeploy.sh --help    print usage and environment variables
#
# Environment variables:
#   SITE_URL              Live site URL (default: https://get.specter.cash)
#   NODE_REPO             Release repo (default: ghostcoin-core/ghost-node)
#   SITE_REPO             Site repo (default: ghostcoin-core/ghost)
#   SITE_REPO_URL         Git clone URL (default: https://github.com/$SITE_REPO.git)
#   STATE_DIR             State directory (default: ${XDG_STATE_HOME:-$HOME/.local/state}/ghost-get-redeploy)
#   GH_CONFIG_DIR         Optional gh CLI config directory
#   VERCEL_ORG_ID         Vercel organization/team ID (required for deploy/--force)
#   VERCEL_PROJECT_ID     Vercel project ID (required for deploy/--force)
#   VERCEL_TOKEN          Vercel deploy token (required for deploy/--force unless VERCEL_TOKEN_FILE is set)
#   VERCEL_TOKEN_FILE     File containing Vercel deploy token
#   NOTIFY_CMD            Optional shell command; receives failure summary on stdin
#                         (with NOTIFY_SUBJECT set) once per (tag, get_commit) failure
set -euo pipefail
umask 077
# Inherited variables keep their export flag. Pass the credential only
# to the publisher and use the authenticated release URL for this run.
export -n VERCEL_TOKEN VERCEL_TOKEN_FILE
unset GET_RELEASE_DIR

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
TRUSTED_GET_DIR="${TRUSTED_GET_DIR:-$(cd -- "$SCRIPT_DIR/.." && pwd -P)}"
RELEASE_KEY_FILE="${RELEASE_KEY_FILE:-$TRUSTED_GET_DIR/release-key.pub}"

NODE_REPO="${NODE_REPO:-ghostcoin-core/ghost-node}"
SITE_REPO="${SITE_REPO:-ghostcoin-core/ghost}"
SITE_REPO_URL="${SITE_REPO_URL:-https://github.com/$SITE_REPO.git}"
SITE_URL="${SITE_URL:-https://get.specter.cash}"
SITE_URL="${SITE_URL%/}"
STATE_DIR="${STATE_DIR:-${XDG_STATE_HOME:-$HOME/.local/state}/ghost-get-redeploy}"
VERCEL_ORG_ID="${VERCEL_ORG_ID:-}"
VERCEL_PROJECT_ID="${VERCEL_PROJECT_ID:-}"
VERCEL_TOKEN="${VERCEL_TOKEN:-}"
VERCEL_TOKEN_FILE="${VERCEL_TOKEN_FILE:-}"
NOTIFY_CMD="${NOTIFY_CMD:-}"
POLL_ATTEMPTS="${POLL_ATTEMPTS:-24}"
POLL_INTERVAL_SECONDS="${POLL_INTERVAL_SECONDS:-5}"

SEMVER_PART='(0|[1-9][0-9]{0,2})'
SEMVER_RE="^v${SEMVER_PART}\.${SEMVER_PART}\.${SEMVER_PART}$"
TAG_RE="^(v${SEMVER_PART}\.${SEMVER_PART}\.${SEMVER_PART}|build-[A-Za-z0-9._-]+)$"
SHA_RE='^[0-9a-f]{40}$'

mode=deploy
LOG=""
FAILED_FOR=""
DEPLOYED_GET=""
LOCK_FILE=""
work=""
fail_key="unknown"
main_get=""

init_paths() {
  SITE_URL="${SITE_URL%/}"
  SITE_REPO_URL="${SITE_REPO_URL:-https://github.com/$SITE_REPO.git}"
  LOG="$STATE_DIR/runs.log"
  FAILED_FOR="$STATE_DIR/failed-for"
  DEPLOYED_GET="$STATE_DIR/deployed-get-commit"
  LOCK_FILE="$STATE_DIR/lock"
}

init_paths

usage() {
  cat <<'EOF'
usage: redeploy.sh [--check|--force|--help]

Checks and publishes the reviewed guide on both installer domains.

Modes:
  (default)   redeploy if the live installer tag or get/ commit is stale
  --check     read-only check; exit 0 only when live site is up to date
  --force     build and deploy even when already up to date
  -h, --help  show this help

Environment variables:
  SITE_URL           default https://get.specter.cash
  NODE_REPO          default ghostcoin-core/ghost-node
  SITE_REPO          default ghostcoin-core/ghost
  SITE_REPO_URL      default https://github.com/$SITE_REPO.git
  STATE_DIR          default ${XDG_STATE_HOME:-$HOME/.local/state}/ghost-get-redeploy
  GH_CONFIG_DIR      optional gh CLI config directory
  VERCEL_ORG_ID      required in deploy/--force mode
  VERCEL_PROJECT_ID  required in deploy/--force mode
  VERCEL_TOKEN       required in deploy/--force mode (or VERCEL_TOKEN_FILE)
  VERCEL_TOKEN_FILE  path to file containing Vercel deploy token
  NOTIFY_CMD         optional command receiving failure summary on stdin
EOF
}

log() {
  echo "$*"
  if [[ $mode != check ]]; then
    mkdir -p "$STATE_DIR"
    printf '%s %s %s\n' "$(date -u +%FT%TZ)" "$mode" "$*" >>"$LOG"
  fi
}

is_valid_tag() {
  local tag="${1:-}"
  [[ $tag =~ $TAG_RE && $tag != v0.0.0 ]]
}

is_semver_tag() {
  local tag="${1:-}"
  [[ $tag =~ $SEMVER_RE && $tag != v0.0.0 ]]
}

# Returns 0 iff candidate ($1) is not a downgrade relative to current ($2).
# Semver tags are compared numerically; legacy build-* tags may upgrade to
# semver, never vice versa; two build-<N>-* tags compare their build numbers.
version_gte() {
  local cand="${1:-}" cur="${2:-}"
  if [[ "$cand" == "$cur" ]]; then
    return 0
  fi
  if is_semver_tag "$cand" && is_semver_tag "$cur"; then
    local c_maj c_min c_pat o_maj o_min o_pat
    IFS=. read -r c_maj c_min c_pat <<<"${cand#v}"
    IFS=. read -r o_maj o_min o_pat <<<"${cur#v}"
    if (( 10#$c_maj != 10#$o_maj )); then
      (( 10#$c_maj > 10#$o_maj ))
      return
    fi
    if (( 10#$c_min != 10#$o_min )); then
      (( 10#$c_min > 10#$o_min ))
      return
    fi
    (( 10#$c_pat >= 10#$o_pat ))
    return
  fi
  if is_semver_tag "$cand" && [[ "$cur" == build-* ]]; then
    return 0
  fi
  if [[ "$cand" == build-* ]] && is_semver_tag "$cur"; then
    return 1
  fi
  if [[ "$cand" =~ ^build-([0-9]+)- ]]; then
    local cn="${BASH_REMATCH[1]}"
    if [[ "$cur" =~ ^build-([0-9]+)- ]]; then
      local on="${BASH_REMATCH[1]}"
      (( 10#$cn >= 10#$on ))
      return
    fi
  fi
  return 1
}

latest_tag() {
  local t
  t=$(gh release view --repo "$NODE_REPO" --json tagName -q .tagName)
  is_valid_tag "$t" || { echo "unexpected latest release tag: '$t'" >&2; return 1; }
  printf '%s' "$t"
}

# The last commit touching get/ on ghost main.
main_get_commit() {
  local c
  c=$(gh api "repos/$SITE_REPO/commits?path=get&sha=main&per_page=1" --jq '.[0].sha')
  [[ $c =~ $SHA_RE ]] || { echo "unexpected last get/ commit on main: '$c'" >&2; return 1; }
  printf '%s' "$c"
}

deployed_get_commit() {
  local c
  c=$(cat "$DEPLOYED_GET" 2>/dev/null || true)
  [[ $c =~ $SHA_RE ]] && printf '%s' "$c" || printf 'none'
}

# The tag the installer at $1 (a URL or a local file) pins: its releases/download/<tag> URL.
pinned_tag() {
  local target="${1:-}" body node_repo_re t
  if [[ -z $target ]]; then
    echo "pinned_tag requires a URL or file path" >&2
    return 1
  fi
  if [[ $target == https://* ]]; then
    body=$(curl -q -fsS --proto "=https" --max-filesize 1048576 --max-time 30 -A "curl/8 ghost-get-redeploy" -H "Cache-Control: no-cache" "$target")
  else
    body=$(cat -- "$target")
  fi
  node_repo_re=${NODE_REPO//./\\.}
  t=$(printf '%s\n' "$body" \
    | grep -Eo "github\.com/${node_repo_re}/releases/download/(v[0-9][^/\"'[:space:]}]*|build-[^/\"'[:space:]}]+)" \
    | head -n1 \
    | sed 's#.*/releases/download/##' || true)
  is_valid_tag "$t" || { echo "no valid releases/download/<tag> in the installer at $target" >&2; return 1; }
  printf '%s' "$t"
}

resolve_vercel_token() {
  local tok=""
  if [[ -n "${VERCEL_TOKEN:-}" ]]; then
    tok="$VERCEL_TOKEN"
  elif [[ -n "${VERCEL_TOKEN_FILE:-}" ]]; then
    if [[ ! -r "$VERCEL_TOKEN_FILE" ]]; then
      echo "VERCEL_TOKEN_FILE is not readable: $VERCEL_TOKEN_FILE" >&2
      return 1
    fi
    tok=$(tr -d '\r\n' <"$VERCEL_TOKEN_FILE")
  fi
  if [[ -z "$tok" ]]; then
    echo "VERCEL_TOKEN or a non-empty VERCEL_TOKEN_FILE is required" >&2
    return 1
  fi
  printf '%s' "$tok"
}

require_deploy_config() {
  local missing=()
  [[ -n "${VERCEL_ORG_ID:-}" ]] || missing+=("VERCEL_ORG_ID")
  [[ -n "${VERCEL_PROJECT_ID:-}" ]] || missing+=("VERCEL_PROJECT_ID")
  if [[ -z "${VERCEL_TOKEN:-}" && -z "${VERCEL_TOKEN_FILE:-}" ]]; then
    missing+=("VERCEL_TOKEN or VERCEL_TOKEN_FILE")
  fi
  if (( ${#missing[@]} > 0 )); then
    local joined
    joined=$(printf '%s, ' "${missing[@]}")
    echo "missing required deploy config: ${joined%, }" >&2
    return 1
  fi
  resolve_vercel_token >/dev/null
}

require_checker() {
  local script="$TRUSTED_GET_DIR/check-guide.mjs"
  [[ -f $script && -s $script && ! -L $script && $(stat -c %h -- "$script") == 1 ]] \
    || fail "trusted guide checker must be a nonempty regular file with one link" "$1"
}

verify_live() {
  local receipt
  require_checker "$1"
  receipt=$(node "$TRUSTED_GET_DIR/check-guide.mjs" live "$1") || return 1
  # Eleven static files and seven root responses per origin.
  [[ $receipt == "verified $1 36 responses from both production origins" ]]
}

verify_provenance() {
  local inventory="$1" revision="$2"
  [[ $revision =~ $SHA_RE && $SITE_REPO == ghostcoin-core/ghost ]] || return 1
  gh attestation verify "$inventory" --repo "$SITE_REPO" \
    --signer-workflow "$SITE_REPO/.github/workflows/ci.yml" \
    --source-ref refs/heads/main --source-digest "$revision" \
    --deny-self-hosted-runners --format json \
    | jq -e 'any(.[].verificationResult.statement;
        .predicate.buildDefinition.internalParameters.github.event_name == "push" and
        (.subject | length == 1 and .[0].name == "GUIDE.json"))' >/dev/null
}

cleanup() {
  [[ -n "$work" && -d "$work" ]] && rm -rf -- "$work"
  return 0
}

fail() {
  local msg="$1" tag="${2:-unknown}"
  log "FAILED (latest=$tag): $msg"
  if [[ $mode != check ]]; then
    mkdir -p "$STATE_DIR"
    if [[ -n "${NOTIFY_CMD:-}" && "$(cat "$FAILED_FOR" 2>/dev/null || true)" != "$fail_key" ]]; then
      local subject
      subject="$SITE_URL did not update to ghost-node $tag"
      printf '%s could not be updated (ghost-node release %s, get/ commit on %s main %s).\n\nError: %s\n\nThe live site was left as it was (unless the deploy itself had already gone out). Log: %s\n' \
        "$SITE_URL" "$tag" "$SITE_REPO" "${main_get:-unknown}" "$msg" "$LOG" \
        | NOTIFY_SUBJECT="$subject" bash -c "$NOTIFY_CMD" \
        || echo "notification command failed" >&2
    fi
    # Rewritten on every failure: its content dedupes notifications, its mtime paces retries.
    printf '%s' "$fail_key" >"$FAILED_FOR"
  fi
  exit 1
}

main() {
  init_paths

  if [[ -n "${GH_CONFIG_DIR:-}" ]]; then
    export GH_CONFIG_DIR
  fi

  mode=deploy
  if (( $# > 1 )); then
    echo "usage: redeploy.sh [--check|--force|--help]" >&2
    exit 2
  fi
  case "${1:-}" in
    "") ;;
    --check) mode=check ;;
    --force) mode=force ;;
    -h|--help) usage; exit 0 ;;
    *) echo "usage: redeploy.sh [--check|--force|--help]" >&2; exit 2 ;;
  esac

  if [[ ! $POLL_ATTEMPTS =~ ^([1-9]|[1-5][0-9]|60)$ ||
        ! $POLL_INTERVAL_SECONDS =~ ^([0-9]|[1-5][0-9]|60)$ ]]; then
    echo "invalid verification polling bounds" >&2
    exit 2
  fi

  # Only one run at a time (a slow deploy must not overlap the next timer tick).
  # In --check mode, avoid creating any files or directories.
  if [[ $mode == check ]]; then
    if [[ -e "$LOCK_FILE" ]]; then
      exec 9<"$LOCK_FILE"
      if ! flock -sn 9; then
        echo "another ghost-get-redeploy run is in progress" >&2
        exit 1
      fi
    fi
  else
    mkdir -p "$STATE_DIR"
    exec 9>"$LOCK_FILE"
    if ! flock -xn 9; then
      echo "another ghost-get-redeploy run is in progress" >&2
      exit 0
    fi
  fi

  local latest live deployed_get cfg_err reason reasons site deploy dist commit built_get built vercel_token url mismatch release_url
  main_get=""
  fail_key="unknown"

  latest=$(latest_tag) || fail "could not read the latest $NODE_REPO release tag"
  fail_key="$latest"
  main_get=$(main_get_commit) || fail "could not read the last get/ commit on $SITE_REPO main" "$latest"
  fail_key="$latest $main_get"
  live=$(pinned_tag "$SITE_URL") || fail "could not read the tag the live installer at $SITE_URL pins" "$latest"
  deployed_get=$(deployed_get_commit)

  if [[ $mode == check ]]; then
    if ! version_gte "$latest" "$live"; then
      log "downgrade refused: live installer pins $live, latest release is $latest"
      exit 1
    fi
    if [[ $live != "$latest" ]]; then
      log "stale: live installer pins $live, latest release is $latest"
      exit 1
    fi
    if [[ $deployed_get != "$main_get" ]]; then
      log "stale: live site was built from get/ commit ${deployed_get:0:12}, main has ${main_get:0:12}"
      exit 1
    fi
    verify_live "$latest" || fail "a production guide or response header differs" "$latest"
    log "ok: live installer pins $live, the latest release; get/ commit ${main_get:0:12} is deployed"
    exit 0
  fi

  if ! version_gte "$latest" "$live"; then
    fail "refusing downgrade: live installer pins $live, latest release is $latest" "$latest"
  fi

  if ! cfg_err=$(require_deploy_config 2>&1); then
    fail "$cfg_err" "$latest"
  fi
  vercel_token=$(resolve_vercel_token) || fail "could not read Vercel deploy token" "$latest"
  # Keep the deploy token out of every child process environment except the
  # single vercel deploy invocation below.
  unset VERCEL_TOKEN VERCEL_TOKEN_FILE

  if [[ $live == "$latest" && $deployed_get == "$main_get" && $mode != force ]]; then
    verify_live "$latest" || fail "a production guide or response header differs" "$latest"
    log "up to date: live installer pins $latest; get/ commit ${main_get:0:12} is deployed"
    rm -f "$FAILED_FOR"
    exit 0
  fi

  # After a failure for this tag and get/ commit, retry at most hourly (not every
  # tick), so a release or page change that never verifies cannot cause a deploy
  # every 15 minutes.
  if [[ $mode == deploy && "$(cat "$FAILED_FOR" 2>/dev/null || true)" == "$fail_key" ]] \
    && [[ -n $(find "$FAILED_FOR" -mmin -60 2>/dev/null) ]]; then
    log "waiting: the last attempt for $latest / get/ ${main_get:0:12} failed under an hour ago (live pins $live)"
    exit 1
  fi

  require_checker "$latest"
  [[ -f "$TRUSTED_GET_DIR/build.mjs" && ! -L "$TRUSTED_GET_DIR/build.mjs" ]] \
    || fail "trusted local build.mjs is missing: $TRUSTED_GET_DIR/build.mjs" "$latest"
  [[ -f "$RELEASE_KEY_FILE" && ! -L "$RELEASE_KEY_FILE" ]] \
    || fail "trusted local release-key.pub is missing: $RELEASE_KEY_FILE" "$latest"
  [[ -f "$TRUSTED_GET_DIR/vercel/config.json" && ! -L "$TRUSTED_GET_DIR/vercel/config.json" ]] \
    || fail "trusted local vercel/config.json is missing: $TRUSTED_GET_DIR/vercel/config.json" "$latest"

  local publisher="$TRUSTED_GET_DIR/publisher/node_modules/.bin/vercel"
  [[ -x $publisher ]] || fail "local locked publisher is missing" "$latest"
  reason=()
  [[ $live != "$latest" ]] && reason+=("live installer pins $live, latest release is $latest")
  [[ $deployed_get != "$main_get" ]] && reason+=("deployed get/ commit ${deployed_get:0:12}, main has ${main_get:0:12}")
  [[ $mode == force ]] && reason+=("--force")
  reasons=$(printf '%s; ' "${reason[@]}")
  log "redeploying: ${reasons%; }"

  trap cleanup EXIT
  work=$(mktemp -d "${TMPDIR:-/tmp}/ghost-get-redeploy.XXXXXX")
  site="$work/ghost"
  dist="$work/dist"
  deploy="$work/deploy"

  # Full history without old blobs, so the last commit touching get/ can be read.
  # Never execute code or read trust roots from this clone; treat it strictly
  # as passive page data.
  git clone --quiet --filter=blob:none --single-branch --branch main "$SITE_REPO_URL" "$site" >&2 \
    || fail "git clone of $SITE_REPO main failed" "$latest"
  commit=$(git -C "$site" rev-parse HEAD)
  built_get=$(git -C "$site" log -1 --format=%H -- get)
  [[ $built_get =~ $SHA_RE ]] || fail "could not read the last get/ commit in the clone of $SITE_REPO main $commit" "$latest"

  [[ $built_get == "$main_get" ]] || fail "guide source moved during preparation" "$latest"

  # Pin the release download URL to the exact validated tag rather than floating
  # releases/latest/download, and run the trusted local builder + pinned key.
  release_url="https://github.com/$NODE_REPO/releases/download/$latest"
  (
    GET_PAGE_DIR="$site/get" \
    GET_RELEASE_KEY_FILE="$RELEASE_KEY_FILE" \
    GET_RELEASE_URL="$release_url" \
    node "$TRUSTED_GET_DIR/build.mjs" "$dist"
  ) >"$work/build.log" 2>&1 \
    || fail "get build failed on $SITE_REPO main $commit: $(tail -n 20 "$work/build.log")" "$latest"

  built=$(pinned_tag "$dist/install.sh") || fail "the built install.sh pins no release tag" "$latest"
  [[ $built == "$latest" ]] || fail "the built install.sh pins $built but the requested release is $latest" "$latest"

  # Exercise the installed checker against this exact build before publishing.
  require_checker "$latest"
  node "$TRUSTED_GET_DIR/check-guide.mjs" manifest >"$work/approved.json" \
    || fail "local checker could not construct the approved guide" "$latest"
  cmp -s "$work/approved.json" "$dist/GUIDE.json" \
    || fail "local checker did not reproduce the approved guide" "$latest"
  verify_provenance "$dist/GUIDE.json" "$commit" \
    || fail "guide lacks a verified main-branch build for this revision" "$latest"

  mkdir -p "$deploy/.vercel"
  printf '{"orgId":"%s","projectId":"%s"}\n' "$VERCEL_ORG_ID" "$VERCEL_PROJECT_ID" >"$deploy/.vercel/project.json" \
    || fail "could not write the Vercel project link" "$latest"
  mkdir -p "$deploy/.vercel/output/static"
  cp -R "$dist/." "$deploy/.vercel/output/static/"
  cp "$TRUSTED_GET_DIR/vercel/config.json" "$deploy/.vercel/output/config.json"

  [[ $(git -C "$site" ls-remote origin refs/heads/main | cut -f1) == "$commit" ]] \
    || fail "main moved before publication" "$latest"
  require_checker "$latest"
  (
    cd "$deploy"
    VERCEL_TELEMETRY_DISABLED=1 VERCEL_ORG_ID="$VERCEL_ORG_ID" VERCEL_PROJECT_ID="$VERCEL_PROJECT_ID" \
      VERCEL_TOKEN="$vercel_token" "$publisher" deploy --prebuilt --prod --yes --non-interactive
  ) >"$work/deploy.log" 2>&1 \
    || fail "provider rejected publication of the guide" "$latest"
  url=$(grep -Eo 'https://[A-Za-z0-9.-]+\.vercel\.app' "$work/deploy.log" | tail -n1 || true)

  mismatch="unverified"
  local attempt confirmed=false
  for (( attempt = 1; attempt <= POLL_ATTEMPTS; attempt++ )); do
    live=$(pinned_tag "$SITE_URL" 2>/dev/null || true)
    mismatch=""
    verify_live "$latest" >"$work/check.log" 2>&1 || mismatch="file, header or response"
    if [[ $live == "$latest" && -z $mismatch ]]; then
      confirmed=true
      break
    fi
    if (( attempt < POLL_ATTEMPTS )); then
      sleep "$POLL_INTERVAL_SECONDS"
    fi
  done
  [[ $live == "$latest" ]] || fail "deployed ${url:-(no url)} from $SITE_REPO main $commit, but $SITE_URL still pins ${live:-nothing} after polling" "$latest"
  [[ $confirmed == true ]] || fail "deployed ${url:-(no url)} from $SITE_REPO main $commit, but $SITE_URL did not pass $mismatch checks after polling" "$latest"

  { printf '%s\n' "$built_get" >"$DEPLOYED_GET.tmp" && mv -f "$DEPLOYED_GET.tmp" "$DEPLOYED_GET"; } \
    || fail "deployed ${url:-(no url)} from $SITE_REPO main $commit, but could not record get/ commit $built_get in $DEPLOYED_GET" "$latest"
  rm -f "$FAILED_FOR"
  log "deployed ${url:-(no url)} from $SITE_REPO main $commit (get/ commit ${built_get:0:12}); $SITE_URL now pins $latest"
}

if [[ "${BASH_SOURCE[0]}" == "$0" ]]; then
  main "$@"
fi

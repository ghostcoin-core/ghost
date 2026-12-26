#!/usr/bin/env bash
# Fetch and authenticate both publisher outputs before using the rotating checkpoint.
set -euo pipefail
shopt -s nullglob dotglob
repo=ghostcoin-core/ghost
[[ "$GITHUB_REPOSITORY" == "$repo" && "$GITHUB_REF" == refs/heads/main ]]
[[ "$GITHUB_SHA" =~ ^[0-9a-f]{40}$ && "$(git rev-parse HEAD)" == "$GITHUB_SHA" ]]
out="$RUNNER_TEMP/review"
mkdir "$out"
for site in webapp wallet; do
  workflow="deploy-$site.yml"
  api="repos/$repo/actions"
  dest="$out/$site"
  mkdir "$dest"
  ready=false
  for _ in {1..60}; do
    runs=$(gh api "$api/workflows/$workflow/runs?branch=main&event=push&head_sha=$GITHUB_SHA")
    if [[ $(jq '.total_count' <<<"$runs") == 0 ]]; then sleep 20; continue; fi
    row=$(jq -er --arg path ".github/workflows/$workflow" --arg sha "$GITHUB_SHA" --arg repo "$repo" '
      select(.total_count == 1) | .workflow_runs[] |
      select(.path == $path and .head_sha == $sha and .head_branch == "main"
        and .event == "push" and .head_repository.full_name == $repo) |
      [.id,.run_attempt,.status] | @tsv' <<<"$runs")
    read -r run attempt status <<<"$row"
    [[ "$run" =~ ^[1-9][0-9]*$ && "$attempt" =~ ^[1-9][0-9]*$ ]]
    artifacts=$(gh api "$api/runs/$run/artifacts")
    if jq -e --arg name "$site-proof-$attempt" 'any(.artifacts[]; .name==$name and (.expired|not))' <<<"$artifacts" >/dev/null; then
      ready=true
      break
    fi
    if [[ "$status" == completed ]]; then echo "Missing $site proof" >&2; exit 1; fi
    sleep 20
  done
  if [[ "$ready" != true ]]; then echo "Timed out waiting for $site proof" >&2; exit 1; fi
  for kind in candidate proof; do
    gh run download "$run" -R "$repo" -n "$site-$kind-$attempt" -D "$dest/$kind"
  done
  bundles=("$dest"/proof/*)
  [[ ${#bundles[@]} == 1 && -f ${bundles[0]} && ! -L ${bundles[0]} ]]
  manifest=SHA256SUMS
  if [[ "$site" == wallet ]]; then manifest=RELEASE.json; fi
  gh attestation verify "$dest/candidate/static/$manifest" -R "$repo" \
    --signer-workflow "$repo/.github/workflows/$workflow" --source-ref refs/heads/main \
    --source-digest "$GITHUB_SHA" --deny-self-hosted-runners --bundle "${bundles[0]}" \
    --format json > "$dest/report.json"
  GITHUB_RUN_ID="$run" GITHUB_RUN_ATTEMPT="$attempt" GITHUB_EVENT_NAME=push \
    node .github/hosting/check-site.mjs verified "$site" "$dest/candidate" "$dest/report.json" > "$dest/verified.json"
  unset run
done

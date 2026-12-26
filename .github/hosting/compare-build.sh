#!/usr/bin/env bash
set -euo pipefail
out="$RUNNER_TEMP/review"
for site in webapp wallet; do
  dest="$out/$site/rebuilt"
  mkdir -p "$dest/static"
  cp -R "$site/dist/." "$dest/static/"
done
node webapp/scripts/hosted-policy.mjs --config > "$out/webapp/rebuilt/config.json"
node -e '
  const headers = require("./wallet/headers.json");
  console.log(JSON.stringify({version: 3, routes: [
    {src: "/(.*)", headers, continue: true}, {handle: "filesystem"}
  ]}, null, 2));
' > "$out/wallet/rebuilt/config.json"
for site in webapp wallet; do
  dest="$out/$site"
  node .github/hosting/check-site.mjs inspect "$site" "$dest/rebuilt" > "$dest/local.json"
  diff --no-dereference -qr "$dest/candidate" "$dest/rebuilt"
  jq -e --slurpfile signed "$dest/verified.json" '. == ($signed[0] | del(.handoff))' "$dest/local.json" >/dev/null
done
{
  echo "Reproduced both signed builds for $GITHUB_SHA. This is not deployment approval."
  for site in webapp wallet; do
    jq -r '"- " + .site + " policy `" + .policy + "`, run and artifact digests `" + .handoff + "`"' "$out/$site/verified.json"
  done
} >> "$GITHUB_STEP_SUMMARY"

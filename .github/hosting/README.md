# Publishing the static clients

The web app and the signing wallet have separate deployment environments.
Each environment needs its own `STATIC_SITE_SHA256` **variable** and
a deploy token scoped to that project. Keep the token at environment
scope. Restrict the environment to the protected production branch,
require a separate approver, prevent self-review and administrator bypass,
and retire superseded credentials after validating their replacements.
Configure the service account and provider restrictions separately.
The workflows cannot enforce those administrative settings.

## Review a change

Use a clean checkout of the proposed source. Inspect the changes to the
publisher, site, dependencies and workflows. Confirm the expected
public network, origins and hosting routes. Run the
[web app build](../../webapp/README.md#check-the-hosted-site) with a
verified public checkpoint and the [wallet build](../../wallet/README.md#build-and-check-a-release).
The currently deployed files need not match a proposed change.
From the root of that checkout, compute the two proposed values locally.

```bash
set -euo pipefail
out=$(mktemp -d)
for site in webapp wallet; do
  mkdir -p "$out/$site/static"
  cp -R "$site/dist/." "$out/$site/static/"
done
node webapp/scripts/hosted-policy.mjs --config > "$out/webapp/config.json"
node -e '
  const headers = require("./wallet/headers.json");
  console.log(JSON.stringify({version: 3, routes: [
    {src: "/(.*)", headers, continue: true}, {handle: "filesystem"}
  ]}, null, 2));
' > "$out/wallet/config.json"
for site in webapp wallet; do
  node .github/hosting/check-site.mjs inspect "$site" "$out/$site"
done
```

Have an authorized reviewer reproduce the build and compare each
`policy` value. Enroll the reviewed lowercase digest in the corresponding
`webapp-production` or `wallet-production` environment before publishing.
Do not copy it from an untrusted job, the public site or a failed deploy.
An absent or stale pin stops deployment. Review a rollback the same way.
The workflow cannot update the pin. A principal who can change both
the workflow and the environment, or publish directly to the provider,
can still bypass this control.

## What each deployment checks

The policy covers the site identity, ordered static paths and file
digests, serving configuration, publisher, verification code, workflow
and dependency lock. The web app's `pin.json` rotates. The build checks
new headers against its trusted starting checkpoint and copies the result
unchanged. The manifest always includes that file. There is no rotating
exception for the wallet.

A separate job attests the full manifest and configuration together.
Another job verifies the signed bundle for this attempt against the
hosted runner, workflow, branch and commit. Re-run **all** jobs to get a
fresh statement for a new attempt. The production job rechecks the
run and attempt, both verified file digests and the environment pin
before and after installing the locked publisher. It publishes only the
current head of the protected branch. The post-deploy check fetches the
root and every file over HTTPS, checks response headers and bytes, and
requires the same manifest before and after the pass.

To repeat that last check for a current release, with its exact checkpoint,
run `node .github/hosting/check-live.mjs "$site" "$out/$site"` for each
site. Treat a mismatch as a failed check. A successful observation at
one origin and time cannot guarantee what another browser receives.

## Automated reproduction

On each protected main push, Reproduce hosted releases uses a fresh runner
with read-only permissions. It authenticates the two signed push artifacts
for that commit and attempt, checks the web checkpoint from a trusted
starting point, rebuilds both clients, and compares every file and route.
The summary identifies the source, runs and digests. To retry, dispatch
the workflow on main while the corresponding push artifacts are available.
Scheduled checkpoint rotations are outside this comparison.

This job shares repository administration with the publishers. It has no
production environment and cannot grant approval or enroll a policy.
The separate reviewer must still check the source and reproduce both
policies under independent control before enrollment.

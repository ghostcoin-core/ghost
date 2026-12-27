# Node installation guide

The installer site serves a static verification guide at both
`get.specter.cash` and `get.ghostcoin.com`. It has no scripts, clipboard
buttons, forms or wallet access. Browsers see the guide. Requests to the
old command endpoints receive plain-text refusals that cannot install
anything. The site never serves code from a signed node release.

## Build from source

[Verify the node source and compare builds](https://github.com/ghostcoin-core/ghost-node/blob/main/docs/source.md).
Installation from source does not use this site, a release signing key
or an auto-update service. Official installers are deferred. Mainnet has
no launch date.

## Future installers

Version 0.2.0 lacks the separate approvals. Wait for a co-signed release.
See the [node release guide](https://github.com/ghostcoin-core/ghost-node/blob/main/docs/emergency-release.md).
First authenticate a local checker, both public approval keys, a build
number and the complete installer digest through an independent channel.
Use a fresh private directory. The checker verifies the release signature
and both offline approvals over the same saved installer. Stop on failure.
Only use the exact local output from a successful check. An attestation
for the guide does not authorize the installer. Windows remains unavailable.

One maintainer can authorize a release using three separate offline keys.
The signatures alone do not prove that different people reviewed the code.
Compare independent builds and choose which release to run. The new
installer defaults to manual updates. Pause any old daily schedule before
migration and follow the verified release guide.

## Verify the guide

Use an independently reviewed, protected source revision. Run these
commands from the repository root in Bash. The manifest binds the complete
file inventory, including the refusal messages, and the hosting configuration.
The live check compares both domains to locally reconstructed bytes and
headers, including the different responses at the root URL.

```bash
set -euo pipefail
work=$(mktemp -d)
node get/check-guide.mjs manifest > "$work/GUIDE.json"
gh attestation verify "$work/GUIDE.json" --repo ghostcoin-core/ghost \
  --signer-workflow ghostcoin-core/ghost/.github/workflows/ci.yml \
  --source-ref refs/heads/main --source-digest "$(git rev-parse HEAD)" \
  --deny-self-hosted-runners
node get/check-guide.mjs live "$(cat get/guide-version)"
```

The signed statement identifies a build. A different account must
independently control the publishing service and approved files for
organizational separation. Test fixtures do not establish that separation.

## Publishing

The trusted publisher runs outside the incoming checkout. Install a
reviewed copy of `get/` in the service directory. Put the two reviewed
package files from `.github/hosting` in its `publisher/` subdirectory.
Use `npm ci --prefix publisher --ignore-scripts --no-audit --no-fund` in
that directory. Restrict write access to the service files, package lock
and project credentials. Keep the service token scoped to the guide
project. Never refresh the trusted copy from an unattended clone.

The [publisher](scripts/redeploy.sh) expects the latest version to
match the reviewed `guide-version`. Updating that file is a separate
review decision. It verifies the release signature on the saved
installer and checks the exact embedded version, then discards the code.
Optional Windows assets cannot enable an installer. A bad signature
stops the build. The site uses only an explicit list of assets identical
to the local approved files and the local route configuration. The
publisher checks the manifest attestation against the exact protected
revision before uploading. A failed live check prevents a success receipt.

Use `scripts/redeploy.sh --check` from the installed guide directory to
check both origins and the publication receipt without deploying.
Run `node --test get/test/*.test.mjs` from the repository root for local
fixtures. The tests use temporary signing keys, simulated requests and
no running node.

The fonts are self-hosted, unmodified latin-subset files from Instrument
Sans and IBM Plex Mono, distributed under the
[SIL Open Font License](fonts/LICENSE.txt).

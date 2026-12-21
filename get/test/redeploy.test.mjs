// get/scripts/redeploy.sh: tag validation, pinned release parsing, read-only
// --check mode, and deploy-mode configuration and notification guards.
// All external tools (gh, curl, git, vercel) are stubbed in a temp PATH.
// Nothing touches the network or live deployment targets.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { chmodSync, existsSync, linkSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const REDEPLOY_SH = fileURLToPath(new URL("../scripts/redeploy.sh", import.meta.url));
const BASE_PATH = process.env.PATH || "/usr/local/bin:/usr/bin:/bin";
const SHA_A = "a".repeat(40);
const SHA_B = "b".repeat(40);

function writeExecutable(filePath, content) {
  writeFileSync(filePath, content, { mode: 0o755 });
  chmodSync(filePath, 0o755);
}

function runBash(snippet, args = [], env = {}) {
  return spawnSync("bash", ["-euo", "pipefail", "-c", snippet, "_", ...args], {
    encoding: "utf8",
    env: {
      PATH: BASE_PATH,
      HOME: tmpdir(),
      ...env,
    },
  });
}

function makeSandbox(t, { latestTag = "v0.1.0", mainCommit = SHA_A, liveTag = "v0.1.0", deployedCommit = SHA_A } = {}) {
  const root = mkdtempSync(join(tmpdir(), "ghost-redeploy-test-"));
  t.after(() => rmSync(root, { recursive: true, force: true }));

  const binDir = join(root, "bin");
  const stateDir = join(root, "state");
  const callsLog = join(root, "canary-calls.log");
  mkdirSync(binDir, { recursive: true });
  mkdirSync(stateDir, { recursive: true });

  if (deployedCommit !== null) {
    writeFileSync(join(stateDir, "deployed-get-commit"), `${deployedCommit}\n`);
  }

  writeExecutable(
    join(binDir, "gh"),
    `#!/usr/bin/env bash
set -euo pipefail
if [[ "\${1:-}" == "release" && "\${2:-}" == "view" ]]; then
  printf '%s\\n' "\${STUB_LATEST_TAG}"
  exit 0
fi
if [[ "\${1:-}" == "api" ]]; then
  printf '%s\\n' "\${STUB_MAIN_COMMIT}"
  exit 0
fi
if [[ -n "\${STUB_STEP:-}" && "$1" == attestation && "$2" == verify ]]; then
  echo '[{"verificationResult":{"statement":{"predicate":{"buildDefinition":{"internalParameters":{"github":{"event_name":"push"}}}},"subject":[{"name":"GUIDE.json"}]}}}]'
  exit 0
fi
echo "unexpected gh invocation: $*" >&2
exit 99
`,
  );

  writeExecutable(
    join(binDir, "curl"),
    `#!/usr/bin/env bash
set -euo pipefail
cat <<EOF
#!/bin/sh
URL="https://github.com/ghostcoin-core/ghost-node/releases/download/\${STUB_LIVE_TAG}/ghost-node-linux-amd64.tar.gz"
EOF
`,
  );

  writeExecutable(
    join(binDir, "node"),
    `#!/usr/bin/env bash
set -euo pipefail
[[ "$1" == */check-guide.mjs && "$2" == live && "$3" == "$STUB_LIVE_TAG" ]] || exit 99
[[ -z "\${VERCEL_TOKEN:-}" && -z "\${VERCEL_TOKEN_FILE:-}" ]] || exit 98
if [[ "\${STUB_QUIET:-0}" != 1 ]]; then
  echo "verified $3 \${STUB_COUNT:-36} responses from both production origins"
fi
exit "\${STUB_LIVE_STATUS:-0}"
`,
  );

  // Canary stubs: --check and failed deploy guards must never invoke git or vercel.
  for (const tool of ["git", "vercel"]) {
    writeExecutable(
      join(binDir, tool),
      `#!/usr/bin/env bash
printf '%s %s\\n' ${tool} "$*" >>"${callsLog}"
echo "unexpected ${tool} call" >&2
exit 98
`,
    );
  }

  const baseEnv = {
    PATH: `${binDir}:${BASE_PATH}`,
    HOME: root,
    STATE_DIR: stateDir,
    SITE_URL: "https://get.specter.cash",
    STUB_LATEST_TAG: latestTag,
    STUB_MAIN_COMMIT: mainCommit,
    STUB_LIVE_TAG: liveTag,
  };

  function run(args = [], extraEnv = {}) {
    return spawnSync(REDEPLOY_SH, args, {
      encoding: "utf8",
      env: { ...baseEnv, ...extraEnv },
    });
  }

  return { root, binDir, stateDir, callsLog, baseEnv, run };
}

test("is_valid_tag accepts semver and legacy build tags and rejects malformed tags", () => {
  const valid = ["v0.0.1", "v0.1.0", "v1.2.3", "v999.999.999", "build-79-be89fb5e16c5"];
  const invalid = ["v0.0.0", "v0.01.0", "v0.1.0-rc1", "v1000.0.0", "latest", "", "v1.2", "build-"];

  for (const tag of valid) {
    const res = runBash('source "$1"; is_valid_tag "$2"', [REDEPLOY_SH, tag]);
    assert.equal(res.status, 0, `expected valid tag '${tag}' to be accepted; stderr=${res.stderr}`);
  }

  for (const tag of invalid) {
    const res = runBash('source "$1"; if is_valid_tag "$2"; then exit 0; else exit 1; fi', [REDEPLOY_SH, tag]);
    assert.equal(res.status, 1, `expected invalid tag '${tag}' to be rejected`);
  }
});

test("pinned_tag extracts semver and legacy build tags from local installer fixtures", (t) => {
  const dir = mkdtempSync(join(tmpdir(), "ghost-pinned-tag-"));
  t.after(() => rmSync(dir, { recursive: true, force: true }));

  const semverFile = join(dir, "install-semver.sh");
  writeFileSync(
    semverFile,
    "#!/bin/sh\nDOWNLOAD='https://github.com/ghostcoin-core/ghost-node/releases/download/v0.1.0/ghost-node-linux-amd64.tar.gz'\n",
  );
  const semverRes = runBash('source "$1"; pinned_tag "$2"', [REDEPLOY_SH, semverFile]);
  assert.equal(semverRes.status, 0, semverRes.stderr);
  assert.equal(semverRes.stdout, "v0.1.0");

  const legacyFile = join(dir, "install-legacy.sh");
  writeFileSync(
    legacyFile,
    "#!/bin/sh\nDOWNLOAD='https://github.com/ghostcoin-core/ghost-node/releases/download/build-79-be89fb5e16c5/ghost-node.tar.gz'\n",
  );
  const legacyRes = runBash('source "$1"; pinned_tag "$2"', [REDEPLOY_SH, legacyFile]);
  assert.equal(legacyRes.status, 0, legacyRes.stderr);
  assert.equal(legacyRes.stdout, "build-79-be89fb5e16c5");

  const paramSemverFile = join(dir, "install-param-semver.sh");
  writeFileSync(
    paramSemverFile,
    "#!/bin/sh\nrelease_url=${GHOST_RELEASE_URL:-https://github.com/ghostcoin-core/ghost-node/releases/download/v0.1.0}\n",
  );
  const paramSemverRes = runBash('source "$1"; pinned_tag "$2"', [REDEPLOY_SH, paramSemverFile]);
  assert.equal(paramSemverRes.status, 0, paramSemverRes.stderr);
  assert.equal(paramSemverRes.stdout, "v0.1.0");

  const paramLegacyFile = join(dir, "install-param-legacy.sh");
  writeFileSync(
    paramLegacyFile,
    "#!/bin/sh\nrelease_url=${GHOST_RELEASE_URL:-https://github.com/ghostcoin-core/ghost-node/releases/download/build-79-be89fb5e16c5}\n",
  );
  const paramLegacyRes = runBash('source "$1"; pinned_tag "$2"', [REDEPLOY_SH, paramLegacyFile]);
  assert.equal(paramLegacyRes.status, 0, paramLegacyRes.stderr);
  assert.equal(paramLegacyRes.stdout, "build-79-be89fb5e16c5");
});

test("pinned_tag rejects prerelease, malformed, wrong-repo, and missing tags", (t) => {
  const dir = mkdtempSync(join(tmpdir(), "ghost-pinned-bad-"));
  t.after(() => rmSync(dir, { recursive: true, force: true }));

  const badCases = [
    ["prerelease", "https://github.com/ghostcoin-core/ghost-node/releases/download/v0.1.0-rc1/ghost-node.tar.gz"],
    ["zero-version", "https://github.com/ghostcoin-core/ghost-node/releases/download/v0.0.0/ghost-node.tar.gz"],
    ["leading-zero", "https://github.com/ghostcoin-core/ghost-node/releases/download/v0.01.0/ghost-node.tar.gz"],
    ["build-meta", "https://github.com/ghostcoin-core/ghost-node/releases/download/v0.1.0+meta/ghost-node.tar.gz"],
    ["latest", "https://github.com/ghostcoin-core/ghost-node/releases/download/latest/ghost-node.tar.gz"],
    ["wrong-repo", "https://github.com/other-org/other-repo/releases/download/v0.1.0/ghost-node.tar.gz"],
    ["missing", "#!/bin/sh\necho no download url here\n"],
  ];

  for (const [name, content] of badCases) {
    const file = join(dir, `${name}.sh`);
    writeFileSync(file, `${content}\n`);
    const res = runBash('source "$1"; pinned_tag "$2"', [REDEPLOY_SH, file]);
    assert.notEqual(res.status, 0, `expected pinned_tag to reject ${name}`);
    assert.match(res.stderr, /no valid releases\/download\/<tag>/);
  }
});

test("--check passes when release tag and get/ commit match, with zero writes or deploys", (t) => {
  const sb = makeSandbox(t, {
    latestTag: "v0.1.0",
    mainCommit: SHA_A,
    liveTag: "v0.1.0",
    deployedCommit: SHA_A,
  });

  const before = readdirSync(sb.stateDir).toSorted();
  const res = sb.run(["--check"]);
  const after = readdirSync(sb.stateDir).toSorted();

  assert.equal(res.status, 0, res.stderr);
  assert.match(res.stdout, /ok: live installer pins v0\.1\.0/);
  assert.deepEqual(after, before);
  assert.equal(existsSync(sb.callsLog), false);
});

test("--check fails with clear stale message when release tag differs, with zero writes or deploys", (t) => {
  const sb = makeSandbox(t, {
    latestTag: "v0.2.0",
    mainCommit: SHA_A,
    liveTag: "v0.1.0",
    deployedCommit: SHA_A,
  });

  const before = readdirSync(sb.stateDir).toSorted();
  const res = sb.run(["--check"]);
  const after = readdirSync(sb.stateDir).toSorted();

  assert.equal(res.status, 1);
  assert.match(res.stdout, /stale: live installer pins v0\.1\.0, latest release is v0\.2\.0/);
  assert.deepEqual(after, before);
  assert.equal(existsSync(sb.callsLog), false);
});

test("--check fails with clear stale message when get/ commit differs and creates nothing when state dir is absent", (t) => {
  const sb = makeSandbox(t, {
    latestTag: "v0.1.0",
    mainCommit: SHA_B,
    liveTag: "v0.1.0",
    deployedCommit: SHA_A,
  });

  const before = readdirSync(sb.stateDir).toSorted();
  const res = sb.run(["--check"]);
  const after = readdirSync(sb.stateDir).toSorted();

  assert.equal(res.status, 1);
  assert.match(res.stdout, new RegExp(`stale: live site was built from get/ commit ${SHA_A.slice(0, 12)}, main has ${SHA_B.slice(0, 12)}`));
  assert.deepEqual(after, before);
  assert.equal(existsSync(sb.callsLog), false);

  // Also verify --check does not even create STATE_DIR when it does not exist.
  const absentState = join(sb.root, "nonexistent-state");
  const res2 = sb.run(["--check"], { STATE_DIR: absentState });
  assert.equal(res2.status, 1);
  assert.match(res2.stdout, /stale: live site was built from get\/ commit none/);
  assert.equal(existsSync(absentState), false);
});

test("deploy mode fails cleanly before touching anything live when Vercel config is unset, and deduplicates NOTIFY_CMD per (tag, get_commit)", (t) => {
  const sb = makeSandbox(t, {
    latestTag: "v0.2.0",
    mainCommit: SHA_A,
    liveTag: "v0.1.0",
    deployedCommit: SHA_A,
  });

  const notifyLog = join(sb.root, "notify.log");
  const notifyScript = join(sb.binDir, "notify-stub");
  writeExecutable(
    notifyScript,
    `#!/usr/bin/env bash
set -euo pipefail
{
  printf '=== NOTIFY ===\\n'
  printf 'SUBJECT: %s\\n' "\${NOTIFY_SUBJECT:-}"
  cat
} >>"${notifyLog}"
`,
  );

  // First failure for (v0.2.0, SHA_A): fails cleanly and notifies once.
  const res1 = sb.run([], { NOTIFY_CMD: notifyScript });
  assert.equal(res1.status, 1);
  assert.match(res1.stdout, /missing required deploy config: VERCEL_ORG_ID, VERCEL_PROJECT_ID, VERCEL_TOKEN or VERCEL_TOKEN_FILE/);
  assert.equal(existsSync(sb.callsLog), false);
  assert.equal(readFileSync(join(sb.stateDir, "failed-for"), "utf8"), `v0.2.0 ${SHA_A}`);

  const log1 = readFileSync(notifyLog, "utf8");
  assert.equal((log1.match(/=== NOTIFY ===/g) || []).length, 1);
  assert.match(log1, /SUBJECT: https:\/\/get\.specter\.cash did not update to ghost-node v0\.2\.0/);
  assert.match(log1, new RegExp(`get/ commit on ghostcoin-core/ghost main ${SHA_A}`));

  // Repeat failure for the same (v0.2.0, SHA_A): must not re-notify.
  const res2 = sb.run([], { NOTIFY_CMD: notifyScript });
  assert.equal(res2.status, 1);
  assert.equal(existsSync(sb.callsLog), false);
  const log2 = readFileSync(notifyLog, "utf8");
  assert.equal((log2.match(/=== NOTIFY ===/g) || []).length, 1);

  // Repeat failure with --force for the same key: still must not re-notify.
  const res3 = sb.run(["--force"], { NOTIFY_CMD: notifyScript });
  assert.equal(res3.status, 1);
  assert.equal(existsSync(sb.callsLog), false);
  const log3 = readFileSync(notifyLog, "utf8");
  assert.equal((log3.match(/=== NOTIFY ===/g) || []).length, 1);

  // New failure key (different get/ commit SHA_B): notifies once for the new key.
  const res4 = sb.run([], { NOTIFY_CMD: notifyScript, STUB_MAIN_COMMIT: SHA_B });
  assert.equal(res4.status, 1);
  assert.equal(existsSync(sb.callsLog), false);
  assert.equal(readFileSync(join(sb.stateDir, "failed-for"), "utf8"), `v0.2.0 ${SHA_B}`);
  const log4 = readFileSync(notifyLog, "utf8");
  assert.equal((log4.match(/=== NOTIFY ===/g) || []).length, 2);
});

test("require_deploy_config accepts VERCEL_TOKEN or readable VERCEL_TOKEN_FILE and rejects unreadable token file", (t) => {
  const dir = mkdtempSync(join(tmpdir(), "ghost-token-test-"));
  t.after(() => rmSync(dir, { recursive: true, force: true }));

  const tokenFile = join(dir, "token");
  writeFileSync(tokenFile, "example-deploy-token\n");

  const withEnvToken = runBash('source "$1"; require_deploy_config && resolve_vercel_token', [REDEPLOY_SH], {
    VERCEL_ORG_ID: "org-example",
    VERCEL_PROJECT_ID: "project-example",
    VERCEL_TOKEN: "inline-example-token",
  });
  assert.equal(withEnvToken.status, 0, withEnvToken.stderr);
  assert.equal(withEnvToken.stdout, "inline-example-token");

  const withTokenFile = runBash('source "$1"; require_deploy_config && resolve_vercel_token', [REDEPLOY_SH], {
    VERCEL_ORG_ID: "org-example",
    VERCEL_PROJECT_ID: "project-example",
    VERCEL_TOKEN_FILE: tokenFile,
  });
  assert.equal(withTokenFile.status, 0, withTokenFile.stderr);
  assert.equal(withTokenFile.stdout, "example-deploy-token");

  const withMissingTokenFile = runBash('source "$1"; require_deploy_config', [REDEPLOY_SH], {
    VERCEL_ORG_ID: "org-example",
    VERCEL_PROJECT_ID: "project-example",
    VERCEL_TOKEN_FILE: join(dir, "does-not-exist"),
  });
  assert.notEqual(withMissingTokenFile.status, 0);
  assert.match(withMissingTokenFile.stderr, /VERCEL_TOKEN_FILE is not readable/);
});

test("--help prints usage and invalid flags exit 2", () => {
  const helpRes = spawnSync(REDEPLOY_SH, ["--help"], { encoding: "utf8" });
  assert.equal(helpRes.status, 0);
  assert.match(helpRes.stdout, /usage: redeploy\.sh/);
  assert.match(helpRes.stdout, /VERCEL_ORG_ID/);

  const badFlag = spawnSync(REDEPLOY_SH, ["--unknown"], { encoding: "utf8" });
  assert.equal(badFlag.status, 2);
  assert.match(badFlag.stderr, /usage: redeploy\.sh/);
});

test("version_gte enforces monotonic semver upgrades and refuses downgrades", () => {
  const upgrades = [
    ["v0.1.0", "v0.1.0"],
    ["v0.1.1", "v0.1.0"],
    ["v0.2.0", "v0.1.9"],
    ["v0.10.0", "v0.9.0"],
    ["v1.0.0", "v0.99.99"],
    ["v0.1.0", "build-79-be89fb5e16c5"],
    ["build-80-abc", "build-79-def"],
  ];
  for (const [cand, cur] of upgrades) {
    const res = runBash('source "$1"; version_gte "$2" "$3"', [REDEPLOY_SH, cand, cur]);
    assert.equal(res.status, 0, `expected ${cand} >= ${cur}`);
  }

  const downgrades = [
    ["v0.1.0", "v0.1.1"],
    ["v0.1.9", "v0.2.0"],
    ["v0.9.0", "v0.10.0"],
    ["build-99-abc", "v0.1.0"],
    ["build-78-abc", "build-79-def"],
  ];
  for (const [cand, cur] of downgrades) {
    const res = runBash('source "$1"; if version_gte "$2" "$3"; then exit 0; else exit 1; fi', [REDEPLOY_SH, cand, cur]);
    assert.equal(res.status, 1, `expected ${cand} < ${cur} to be refused`);
  }
});

test("redeploy.sh refuses release downgrades in both --check and deploy modes without touching git or vercel", (t) => {
  const sb = makeSandbox(t, {
    latestTag: "v0.1.0",
    mainCommit: SHA_A,
    liveTag: "v0.2.0",
    deployedCommit: SHA_A,
  });

  const checkRes = sb.run(["--check"]);
  assert.equal(checkRes.status, 1);
  assert.match(checkRes.stdout, /downgrade refused: live installer pins v0\.2\.0, latest release is v0\.1\.0/);
  assert.equal(existsSync(sb.callsLog), false);

  const deployRes = sb.run([], {
    VERCEL_ORG_ID: "org-example",
    VERCEL_PROJECT_ID: "project-example",
    VERCEL_TOKEN: "secret-example-token",
  });
  assert.equal(deployRes.status, 1);
  assert.match(deployRes.stdout, /refusing downgrade: live installer pins v0\.2\.0, latest release is v0\.1\.0/);
  assert.equal(existsSync(sb.callsLog), false);
});

test("redeploy.sh never executes code from the cloned repo and passes VERCEL_TOKEN via env only", () => {
  const source = readFileSync(REDEPLOY_SH, "utf8");
  assert.doesNotMatch(source, /node --test/, "must not execute tests from an untrusted git clone");
  assert.doesNotMatch(source, /cd "\$site" && node/, "must not execute build.mjs from the cloned repo");
  assert.doesNotMatch(source, /--token/, "must not expose VERCEL_TOKEN on process argv");
  assert.match(source, /unset VERCEL_TOKEN VERCEL_TOKEN_FILE/, "must strip VERCEL_TOKEN before non-deploy subprocesses");
  assert.match(source, /GET_RELEASE_KEY_FILE="\$RELEASE_KEY_FILE"/, "must pin trusted local release key");
  assert.match(source, /GET_RELEASE_URL="\$release_url"/, "must pin exact release download tag URL");
  assert.doesNotMatch(source, /\$site\/get\/vercel\/config\.json/, "must not deploy routing config from untrusted clone");
  assert.match(source, /cp "\$TRUSTED_GET_DIR\/vercel\/config\.json"/, "must deploy trusted local vercel routing config");
});

test("a matching tag and receipt cannot hide changed live files or headers", t => {
  const sb = makeSandbox(t);
  const check = sb.run(["--check"], { STUB_LIVE_STATUS: "1" });
  assert.equal(check.status, 1);
  assert.match(check.stdout, /guide or response header differs/);
  assert.equal(existsSync(sb.callsLog), false);
});

test("only a successful complete guide attestation permits the publication check", t => {
  const sb = makeSandbox(t);
  const verify = (event, name, result) => {
    const statement = { predicate: { buildDefinition: { internalParameters: { github: { event_name: event } } } }, subject: [{ name }] };
    const data = [{ verificationResult: { statement } }];
    return runBash('source "$1"; gh() { printf "%s" "$STUB_REPORT"; return "$STUB_RESULT"; }; verify_provenance GUIDE.json "$2"',
      [REDEPLOY_SH, SHA_A], { ...sb.baseEnv, STUB_REPORT: JSON.stringify(data), STUB_RESULT: String(result) });
  };
  assert.equal(verify("push", "GUIDE.json", 0).status, 0);
  assert.notEqual(verify("push", "GUIDE.json", 1).status, 0);
  assert.notEqual(verify("pull_request", "GUIDE.json", 0).status, 0);
  assert.notEqual(verify("push", "different", 0).status, 0);
});

test("polling cannot be disabled to skip both origin checks", t => {
  const sb = makeSandbox(t, { deployedCommit: SHA_B });
  for (const invalid of ["0", "-1", "99", "08", "1+1"]) {
    const result = sb.run(["--force"], { POLL_ATTEMPTS: invalid });
    assert.equal(result.status, 2);
    assert.match(result.stderr, /invalid verification polling bounds/);
    assert.equal(readFileSync(join(sb.stateDir, "deployed-get-commit"), "utf8").trim(), SHA_B);
    assert.equal(existsSync(sb.callsLog), false);
  }
});

test("an empty or partial live check cannot authorize a receipt", t => {
  const sb = makeSandbox(t);
  for (const failure of [{ STUB_QUIET: "1" }, { STUB_COUNT: "18" }, { STUB_COUNT: "30" }, { STUB_COUNT: "35" }]) {
    const result = sb.run(["--check"], failure);
    assert.equal(result.status, 1);
    assert.match(result.stdout, /guide or response header differs/);
    assert.equal(existsSync(sb.callsLog), false);
  }
});

test("publication and live checks require a regular checker with one link", t => {
  for (const variant of ["missing", "directory", "empty", "dangling", "symlink", "hardlink"]) {
    const sb = makeSandbox(t, { deployedCommit: SHA_B });
    const checker = join(sb.root, "check-guide.mjs");
    const original = join(sb.root, "other.mjs");
    writeFileSync(original, "export {};");
    if (variant === "directory") mkdirSync(checker);
    if (variant === "empty") writeFileSync(checker, "");
    if (variant === "dangling") symlinkSync("absent", checker);
    if (variant === "symlink") symlinkSync(original, checker);
    if (variant === "hardlink") linkSync(original, checker);
    const env = { TRUSTED_GET_DIR: sb.root, VERCEL_TOKEN: "fixture", VERCEL_PROJECT_ID: "project", VERCEL_ORG_ID: "org" };
    const deploy = sb.run(["--force"], env);
    assert.equal(deploy.status, 1, variant);
    assert.match(deploy.stdout, /trusted guide checker/, variant);
    assert.equal(existsSync(sb.callsLog), false);
    assert.equal(readFileSync(join(sb.stateDir, "deployed-get-commit"), "utf8").trim(), SHA_B);
    const check = sb.run(["--check"], { ...env, STUB_MAIN_COMMIT: SHA_B });
    assert.equal(check.status, 1, variant);
    assert.match(check.stdout, /trusted guide checker/, variant);
  }
});

test("the local checker must reproduce the build before publication and confirm it afterwards", t => {
  for (const step of ["manifest", "origin", "complete"]) {
    const sb = makeSandbox(t, { deployedCommit: SHA_B });
    const publisher = join(sb.root, "publisher", "node_modules", ".bin");
    mkdirSync(publisher, { recursive: true });
    mkdirSync(join(sb.root, "vercel"));
    for (const path of ["build.mjs", "check-guide.mjs", "release-key.pub", "vercel/config.json"]) {
      writeFileSync(join(sb.root, path), "fixture");
    }
    writeExecutable(join(sb.binDir, "git"), `#!/usr/bin/env bash
set -eu
[[ -z "\${VERCEL_TOKEN:-}" ]] || exit 99
if [[ "$1" == clone ]]; then exit 0; fi
echo "$STUB_MAIN_COMMIT"
`);
    writeExecutable(join(sb.binDir, "node"), `#!/usr/bin/env bash
set -eu
[[ -z "\${VERCEL_TOKEN:-}" ]] || exit 99
if [[ "$1" == */build.mjs ]]; then
  mkdir "$2"
  echo "$GET_RELEASE_URL/asset" >"$2/install.sh"
  echo inventory >"$2/GUIDE.json"
elif [[ "$2" == manifest ]]; then
  if [[ "$STUB_STEP" == manifest ]]; then echo changed; else echo inventory; fi
elif [[ "$2" == live && "$STUB_STEP" == complete ]]; then
  echo "verified $3 36 responses from both production origins"
else
  exit 1
fi
`);
    writeExecutable(join(publisher, "vercel"), `#!/usr/bin/env bash
set -eu
[[ "$VERCEL_TOKEN" == fixture && -s .vercel/output/static/GUIDE.json ]] || exit 99
echo published >"$STATE_DIR/published"
`);
    const result = sb.run([], {
      STUB_STEP: step, POLL_ATTEMPTS: "1", POLL_INTERVAL_SECONDS: "0", TRUSTED_GET_DIR: sb.root,
      VERCEL_TOKEN: "fixture", VERCEL_PROJECT_ID: "project", VERCEL_ORG_ID: "org",
    });
    assert.equal(result.status, step === "complete" ? 0 : 1, result.stdout + result.stderr);
    assert.equal(existsSync(join(sb.stateDir, "published")), step !== "manifest", result.stdout);
    assert.equal(readFileSync(join(sb.stateDir, "deployed-get-commit"), "utf8").trim(), step === "complete" ? SHA_A : SHA_B);
  }
});

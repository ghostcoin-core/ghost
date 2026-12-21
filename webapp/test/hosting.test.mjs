// The hosted site: webapp/vercel/config.json sets the page's security
// headers and content types, and the deploy workflow builds with build.sh
// and deploys the result as a prebuilt site with a pinned Vercel CLI, only
// after a merge. Both files are read as text; nothing is built.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { chmodSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { publisherRun } from "../scripts/checkpoint-source.mjs";
import { hostedConfig, hostedPage, hostedPolicy } from "../scripts/hosted-policy.mjs";
import { DEFAULT_ENDPOINT, PUBLIC_ENDPOINTS } from "../src/rpc.mjs";

const read = (path) => readFileSync(new URL(path, import.meta.url), "utf8");
const config = JSON.parse(read("../vercel/config.json"));
const workflow = read("../../.github/workflows/deploy-webapp.yml");
const page = read("../index.html");
const buildScript = read("../build.sh");

// The route every path takes, with its headers.
function allPaths() {
  const route = config.routes.find((r) => r.src === "/(.*)");
  assert.ok(route, "config.json has a route for all paths");
  return route;
}

function header(name) {
  const headers = allPaths().headers;
  const key = Object.keys(headers).find((k) => k.toLowerCase() === name.toLowerCase());
  assert.ok(key, `config.json sets ${name}`);
  return headers[key];
}

function pagePolicy() {
  const match = page.match(/<meta http-equiv="Content-Security-Policy" content="([^"]+)">/);
  assert.ok(match, "index.html carries a Content-Security-Policy");
  return match[1];
}

const directives = (policy) =>
  policy
    .split(";")
    .map((d) => d.trim())
    .filter(Boolean);

test("config.json is a version 3 Build Output config whose headers route continues", () => {
  assert.equal(config.version, 3);
  const route = allPaths();
  assert.equal(route.continue, true);
  assert.equal(config.routes.indexOf(route), 0, "the header route comes first");
});

test("the Content-Security-Policy header is the page's policy plus frame-ancestors 'none'", () => {
  const served = directives(header("Content-Security-Policy"));
  const ancestors = served.filter((d) => d.startsWith("frame-ancestors"));
  assert.deepEqual(ancestors, ["frame-ancestors 'none'"]);
  // A meta tag cannot carry frame-ancestors; everything else is the page's text.
  assert.deepEqual(
    served.filter((d) => !d.startsWith("frame-ancestors")),
    directives(pagePolicy()),
  );
  assert.equal(header("Content-Security-Policy"), `${pagePolicy()}; frame-ancestors 'none'`);
  assert.ok(!header("Content-Security-Policy").includes("unsafe-" + "inline"));
});

test("the other security headers are set", () => {
  assert.equal(header("Referrer-Policy"), "no-referrer");
  assert.equal(header("X-Content-Type-Options"), "nosniff");
  // Pop-ups keep their opener: the pop-up wallet on its own origin answers
  // the page over postMessage, which a same-origin policy would cut.
  assert.equal(header("Cross-Origin-Opener-Policy"), "same-origin-allow-popups");
  // The embedder policy, for the threaded prover's shared memory.
  assert.equal(header("Cross-Origin-Embedder-Policy"), "require-corp");
  assert.equal(header("X-Frame-Options"), "DENY");
});

test("the WebAssembly modules are served as application/wasm and SHA256SUMS as text", () => {
  // The modules' names in dist, as build.sh copies them.
  const wasm = [...buildScript.matchAll(/"\$dist\/([\w.-]+\.wasm)"/g)].map((m) => m[1]);
  assert.deepEqual(wasm, ["ghost_webapp_wasm.wasm", "ghost_webapp_wasm_threads.wasm"]);
  for (const name of wasm) assert.equal(config.overrides?.[name]?.contentType, "application/wasm", name);
  assert.match(config.overrides?.SHA256SUMS?.contentType ?? "", /^text\/plain/);
});

test("the config injects nothing and rewrites no path", () => {
  const text = read("../vercel/config.json").toLowerCase();
  for (const word of ["analytics", "insights", "<script", "toolbar"]) {
    assert.ok(!text.includes(word), `config.json mentions ${word}`);
  }
  for (const route of config.routes) {
    assert.ok(!("dest" in route) && !("status" in route), JSON.stringify(route));
  }
});

test("the workflow runs after a merge to main, every two hours or by hand, never on a proposed change", () => {
  const on = workflow.slice(workflow.indexOf("\non:"), workflow.indexOf("\npermissions:"));
  assert.match(on, /\n {2}push:\n {4}branches: \[main\]\n/);
  assert.match(on, /\n {2}workflow_dispatch:/);
  // The schedule keeps the served pin fresh (make-pin.mjs): every two hours.
  assert.match(on, /\n {2}schedule:\n {4}- cron: "\d+ \*\/2 \* \* \*"\n/);
  const triggers = [...on.matchAll(/^ {2}(\w+):/gm)].map((m) => m[1]);
  assert.deepEqual(triggers, ["push", "schedule", "workflow_dispatch"]);
  assert.ok(!workflow.includes("pull_" + "request"));
  assert.match(workflow, /runs-on: ubuntu-/);
  assert.doesNotMatch(workflow, /self-hosted/);
});

test("every action is pinned by commit", () => {
  const uses = [...workflow.matchAll(/uses: (\S+)/g)].map((m) => m[1]);
  assert.ok(uses.length > 0);
  for (const use of uses) {
    assert.match(use, /@[0-9a-f]{40}$/, use);
  }
});

test("the workflow builds with build.sh's toolchain and lays out the prebuilt site", () => {
  const toolchain = buildScript.match(/^toolchain="([^"]+)"/m)[1];
  assert.match(workflow, new RegExp(`RUST_TOOLCHAIN: ${toolchain.replaceAll(".", "\\.")}\\n`));
  assert.match(workflow, /rustup toolchain install "\$RUST_TOOLCHAIN"/);
  // A fresh pin of the public test network, built into dist as pin.json.
  for (const publish of [workflow, read("../../.github/workflows/deploy-wallet.yml")]) {
    assert.match(publish, /if: github\.ref == 'refs\/heads\/main'/);
    assert.match(publish, /cargo build --locked --release [^\n]+--example check_pin/);
    assert.match(publish, /node webapp\/scripts\/check-pin-fixture\.mjs/);
    assert.match(publish, /node webapp\/scripts\/make-pin\.mjs --out "\$RUNNER_TEMP\/pin\.json" --verified-start "\$from"/);
    assert.match(publish, /run-id: \$\{\{ steps\.prior\.outputs\.run \}\}/);
  }
  assert.match(workflow, /run: GHOST_PIN_FILE="\$RUNNER_TEMP\/pin\.json" webapp\/build\.sh\n/);
  const names = steps().map((x) => x.name);
  assert.ok(names.indexOf("Take the pin of the public test network") < names.indexOf("Build the web app"), names.join(", "));
  assert.match(workflow, /cp -R webapp\/dist\/\. \.vercel\/output\/static\//);
  assert.match(workflow, /node webapp\/scripts\/hosted-policy\.mjs --config > \.vercel\/output\/config\.json/);
});

test("hosted page and response restrict connections to the configured nodes", () => {
  const html = hostedPage(page);
  assert.match(html, /<html lang="en" data-hosted-rpc>/);
  const meta = html.match(/<meta http-equiv="Content-Security-Policy" content="([^"]+)">/)[1];
  const header = hostedConfig().routes[0].headers["Content-Security-Policy"];
  const allowed = ["connect-src", "'self'", DEFAULT_ENDPOINT, ...PUBLIC_ENDPOINTS].join(" ");
  for (const policy of [meta, header]) {
    assert.deepEqual(directives(policy).filter((rule) => rule.startsWith("connect-src")), [allowed]);
  }
  assert.equal(meta, hostedPolicy(pagePolicy()));
  assert.match(buildScript, /hosted-policy\.mjs.*--page/);
  assert.throws(() => hostedPolicy("default-src 'none'"));
  assert.throws(() => hostedPolicy(pagePolicy() + "; connect-src *"));
});

test("the publisher and its dependency tree have locked versions and integrity checks", () => {
  const manifest = JSON.parse(read("../../.github/hosting/package.json"));
  const { packages } = JSON.parse(read("../../.github/hosting/package-lock.json"));
  assert.match(manifest.dependencies.vercel, /^\d+\.\d+\.\d+$/);
  assert.equal(packages["node_modules/vercel"].version, manifest.dependencies.vercel);
  for (const [name, pkg] of Object.entries(packages)) {
    if (name === "") continue;
    assert.match(pkg.integrity, /^sha512-[a-zA-Z0-9+/]+=*$/, name);
    assert.equal(new URL(pkg.resolved).origin, "https://registry.npmjs.org", name);
  }
});

test("both publishers isolate credentials and deploy the same immutable build they attest", () => {
  for (const [id, manifest] of [["wallet", "RELEASE.json"], ["webapp", "SHA256SUMS"]]) {
    const publish = read("../../.github/workflows/deploy-" + id + ".yml");
    const [build, other] = publish.split("\n  attest:\n");
    const [attest, deploy] = other.split("\n  deploy:\n");
    for (const [, name] of publish.matchAll(/uses: (\S+)/g)) assert.match(name, /@[0-9a-f]{40}$/);
    assert.doesNotMatch(build + attest, /secrets\.|VERCEL_TOKEN/);
    assert.doesNotMatch(build + deploy, /id-token: write|attestations: write/);
    assert.doesNotMatch(attest, /checkout@|run:/);
    assert.match(build, /candidate: .*steps\.candidate\.outputs\.artifact-id/);
    for (const job of [attest, deploy]) assert.match(job, /artifact-ids: .*needs\.build\.outputs\.candidate/);
    assert.match(attest, /uses: actions\/attest@/);
    assert.ok(attest.includes("subject-path: candidate/static/" + manifest));
    assert.match(deploy, /needs: \[build, attest\]/);
    assert.ok(deploy.includes("environment: " + id + "-production"));
    assert.match(deploy, /npm ci --prefix \.github\/hosting --ignore-scripts/);
    assert.doesNotMatch(deploy, /npm install|--global/);
    const [prepare, publishAndCheck] = deploy.split("- name: Deploy to production");
    const [production, check] = publishAndCheck.split("- name: Check the live");
    assert.doesNotMatch(prepare + check, /secrets\./);
    assert.match(prepare, /git ls-remote origin refs\/heads\/main/);
    assert.match(production, /if: steps\.head\.outputs\.current == 'true'/);
    assert.match(production, /vercel deploy --prebuilt --prod/);
    const prefix = id === "wallet" ? "VERCEL_WALLET_" : "VERCEL_";
    for (const name of ["VERCEL_ORG_ID", prefix + "TOKEN", prefix + "PROJECT_ID"]) assert.ok(production.includes("secrets." + name + " "), name);
    assert.match(check, /if: steps\.head\.outputs\.current == 'true'/);
    assert.ok(check.includes(".vercel/output/static/" + manifest));
  }
});

// The workflow steps, by name, in order, each with its text.
function steps() {
  const body = workflow.slice(workflow.indexOf("\n    steps:\n"));
  return body
    .split(/\n {6}- /)
    .slice(1)
    .map((text) => ({ name: text.match(/^(?:uses: \S+[^\n]*\n {8})?name: ([^\n]+)/)?.[1] ?? text.split("\n")[0], text }));
}

test("only the head of main deploys, and a newer run never cancels one in progress", () => {
  assert.match(workflow, /\nconcurrency:\n {2}group: deploy-webapp\n {2}cancel-in-progress: false\n/);
  assert.doesNotMatch(workflow, /cancel-in-progress: true/);
  const all = steps();
  const names = all.map((s) => s.name);
  const check = names.indexOf("Skip if not the head of main");
  const deploy = names.indexOf("Deploy to production");
  const live = names.indexOf("Check the live site");
  assert.ok(check >= 0, "the workflow checks the head of main");
  assert.ok(deploy > check && live > deploy, names.join(", "));
  const head = all[check].text;
  assert.match(head, /\n {8}id: head\n/);
  assert.match(head, /git ls-remote origin refs\/heads\/main/);
  assert.match(head, /"\$head" = "\$GITHUB_SHA"/);
  assert.match(head, /current=false/);
  assert.match(head, /::notice /);
  for (const i of [deploy, live]) {
    assert.match(all[i].text, /\n {8}if: steps\.head\.outputs\.current == 'true'\n/, names[i]);
  }
});

test("the signed manifest must match after a bounded propagation wait", () => {
  const live = steps().find((s) => s.name === "Check the live site").text;
  const command = live.split("\n        run: |\n")[1].split("\n          node -e '")[0]
    .split("\n").map((line) => line.replace(/^ {10}/, "")).join("\n");
  assert.match(command, /\nwait_manifest\s*$/);
  for (const [stale, status, attempts] of [[0, 0, 1], [2, 0, 3], [6, 0, 7], [7, 1, 7], [-1, 22, 1]]) {
    const dir = mkdtempSync(join(tmpdir(), "checkpoint-"));
    try {
      const run = spawnSync("bash", ["-c", `
        set -euo pipefail
        mkdir -p .vercel/output/static
        printf current > .vercel/output/static/SHA256SUMS
        curl() {
          echo attempt
          [[ "\${!#}" == "$SITE/SHA256SUMS" ]] || exit 9
          if (( remaining < 0 )); then return 22; fi
          if (( remaining > 0 )); then
            printf old > "$live/SHA256SUMS"
            remaining=$((remaining - 1))
          else
            printf current > "$live/SHA256SUMS"
          fi
        }
        sleep() { [[ "$1" == 5 ]]; }
        ${command}
      `], {
        cwd: dir, encoding: "utf8",
        env: { PATH: process.env.PATH, TMPDIR: dir, SITE: "https://example.com", remaining: String(stale) },
      });
      assert.equal(run.status, status, run.stderr);
      assert.equal(run.stdout.match(/^attempt$/gm)?.length, attempts);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
});

// The head check's script, run with a stand-in git whose ls-remote prints the
// given head of main (or fails), for each kind of run.
function runHeadCheck({ event, ref, sha, head }) {
  const script = steps()
    .find((s) => s.name === "Skip if not the head of main")
    .text.split("\n        run: |\n")[1]
    .split("\n")
    .map((line) => line.replace(/^ {10}/, ""))
    .join("\n");
  const dir = mkdtempSync(join(tmpdir(), "head-check-"));
  try {
    const git = join(dir, "git");
    const out = head === null ? "exit 128" : `printf '%s\\trefs/heads/main\\n' ${head}`;
    writeFileSync(git, `#!/bin/sh\n[ "$1 $2 $3" = "ls-remote origin refs/heads/main" ] || exit 2\n${out}\n`);
    chmodSync(git, 0o755);
    const output = join(dir, "output");
    writeFileSync(output, "");
    const run = spawnSync("bash", ["-c", script], {
      encoding: "utf8",
      env: {
        PATH: `${dir}:${process.env.PATH}`,
        GITHUB_EVENT_NAME: event,
        GITHUB_REF: ref,
        GITHUB_SHA: sha,
        GITHUB_OUTPUT: output,
      },
    });
    return { status: run.status, stdout: run.stdout, output: readFileSync(output, "utf8") };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("the head check deploys only main's current head, for pushes, scheduled and manual runs", () => {
  const a = "a".repeat(40);
  const b = "b".repeat(40);
  for (const event of ["push", "schedule", "workflow_dispatch"]) {
    const current = runHeadCheck({ event, ref: "refs/heads/main", sha: a, head: a });
    assert.equal(current.status, 0, event);
    assert.equal(current.output, "current=true\n", event);
    const stale = runHeadCheck({ event, ref: "refs/heads/main", sha: a, head: b });
    assert.equal(stale.status, 0, event);
    assert.equal(stale.output, "current=false\n", event);
    assert.match(stale.stdout, /^::notice /m, event);
  }
  const branch = runHeadCheck({ event: "workflow_dispatch", ref: "refs/heads/other", sha: a, head: a });
  assert.equal(branch.output, "current=false\n");
  const unreadable = runHeadCheck({ event: "push", ref: "refs/heads/main", sha: a, head: null });
  assert.notEqual(unreadable.status, 0);
  assert.doesNotMatch(unreadable.output, /current=true/);
});

test("the previous checkpoint must come from a completed main publisher in the same repository", async () => {
  const artifact = {
    id: 55, name: "verified-network-6777972", expired: false, size_in_bytes: 500,
    workflow_run: { id: 14, head_branch: "main", head_sha: "abc", repository_id: 3, head_repository_id: 3 },
  };
  const repo = { full_name: "example/project" };
  const run = {
    id: 14, repository: repo, head_repository: repo, head_branch: "main", head_sha: "abc",
    path: ".github/workflows/deploy-webapp.yml", event: "push", conclusion: "success",
  };
  const select = (change, fields = {}) => publisherRun(async (p) => p === "runs/14"
    ? { ...run, ...change } : { artifacts: [{ ...artifact, ...fields }] }, repo.full_name, "3");
  assert.equal(await select({}), 14);
  assert.equal(await select({ event: "schedule" }), 14);
  for (const change of [
    { event: "pull_request" }, { head_branch: "test" }, { head_sha: "def" },
    { conclusion: "failure" }, { path: ".github/workflows/ci.yml" }, { head_repository: null },
  ]) assert.equal(await select(change), null);
  assert.equal(await select({}, { expired: true }), null);
  assert.equal(await select({}, { workflow_run: { ...artifact.workflow_run, repository_id: 8 } }), null);
  await assert.rejects(select({}, { size_in_bytes: 16385 }), /size/);
});

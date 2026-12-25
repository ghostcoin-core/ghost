import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { linkSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { inspect, checkPolicy, checkRun } from "../../.github/hosting/check-site.mjs";
import { checkLive } from "../../.github/hosting/check-live.mjs";
import { hostedConfig } from "../scripts/hosted-policy.mjs";

const web = "webapp";
const basePin = JSON.parse(readFileSync(new URL("../scripts/verified-start.json", import.meta.url)));
const headers = JSON.parse(readFileSync(new URL("../../wallet/headers.json", import.meta.url)));
const cli = fileURLToPath(new URL("../../.github/hosting/check-site.mjs", import.meta.url));
const json = value => JSON.stringify(value, null, 2) + "\n";

function fixture(t, site, options = {}) {
  const dir = mkdtempSync(join(tmpdir(), "static-"));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const config = site === web ? hostedConfig() : {
    version: 3, routes: [{ src: "/(.*)", headers, continue: true }, { handle: "filesystem" }],
  };
  writeFileSync(join(dir, "config.json"), json(config));
  mkdirSync(join(dir, "static", "src"), { recursive: true });
  const data = {
    "index.html": '<script type="module" src="src/app.mjs"></script>',
    "src/app.mjs": "export const name = 'test';\n",
    ...site === web ? { "pin.json": JSON.stringify(basePin) + "\n" } : {},
    ...options,
  };
  const list = Object.keys(data).sort().map(name => {
    writeFileSync(join(dir, "static", name), data[name]);
    return [name, createHash("sha256").update(data[name]).digest("hex")];
  });
  const manifest = site === web ? "SHA256SUMS" : "RELEASE.json";
  const content = site === web ? list.map(([file, sum]) => sum + "  " + file + "\n").join("") :
    json({ files: Object.fromEntries(list) });
  writeFileSync(join(dir, "static", manifest), content);
  return dir;
}

test("the app entry must load as a module", async t => {
  for (const page of [
    '<script src="src/app.mjs"></script>',
    '<!-- <script type="module" src="src/app.mjs"></script> -->',
  ]) {
    const dir = fixture(t, web, { "index.html": page });
    await assert.rejects(checkLive(web, dir, () => assert.fail("unexpected request"), async () => {}), /missing app entry/);
  }
});

test("imports between packaged modules cannot replace the page entry point", async t => {
  const dir = fixture(t, web, {
    "index.html": '<script type="module" src="src/helper.mjs"></script>',
    "src/helper.mjs": 'import "./app.mjs";',
    "src/app.mjs": 'import "./helper.mjs";',
  });
  await assert.rejects(checkLive(web, dir, () => assert.fail("unexpected request"), async () => {}), /missing app entry/);
});

test("a changing public checkpoint still requires an exact manifest and verified bytes", t => {
  const first = inspect(web, fixture(t, web));
  const changed = fixture(t, web, { "pin.json": JSON.stringify({ ...basePin, totalWork: "123" }) + "\n" });
  const second = inspect(web, changed);
  assert.equal(first.policy, second.policy);
  assert.notDeepEqual(first.subjects, second.subjects);
  const run = (candidate, env = {}) => spawnSync(process.execPath, [cli, "publish", web, changed], {
    env: {
      STATIC_SITE_SHA256: candidate.policy,
      GITHUB_RUN_ID: "123", GITHUB_RUN_ATTEMPT: "2",
      VERIFIED_FILES: ["123", "2", candidate.subjects.SHA256SUMS, candidate.subjects["config.json"]].join("."),
      ...env,
    },
  });
  assert.equal(run(second).status, 0);
  assert.notEqual(run(first).status, 0);
  // Retrying only the deploy job can carry the old verified outputs.
  for (const override of [{ GITHUB_RUN_ID: "456" }, { GITHUB_RUN_ATTEMPT: "3" }, { GITHUB_RUN_ATTEMPT: "" }]) {
    assert.notEqual(run(second, override).status, 0);
  }
  for (const name of ["STATIC_SITE_SHA256", "VERIFIED_FILES"]) assert.notEqual(run(second, { [name]: "" }).status, 0);
  for (const pin of [{}, { ...basePin, extra: 1 }, { ...basePin, chainId: "0" },
    { ...basePin, totalWork: "9".repeat(79) }, { ...basePin, keyBlocks: [] }]) {
    assert.throws(() => inspect(web, fixture(t, web, { "pin.json": JSON.stringify(pin) + "\n" })), /checkpoint/);
  }
});

for (const site of ["wallet", web]) {
  test(site + " requires an exact file set, routes and separately enrolled content", t => {
    const sample = inspect(site, fixture(t, site));
    checkPolicy(sample, sample.policy);
    for (const value of ["", null, sample.policy + "0"]) assert.throws(() => checkPolicy(sample, value), /environment pin/);
    const replaced = inspect(site, fixture(t, site, { "src/app.mjs": "changed" }));
    assert.throws(() => checkPolicy(replaced, sample.policy), /environment pin/);
    for (const mutate of [
      dir => writeFileSync(join(dir, "config.json"), "{}"),
      dir => writeFileSync(join(dir, "static/index.html"), "changed"),
      dir => writeFileSync(join(dir, "static", sample.manifest), "{}"),
      dir => writeFileSync(join(dir, "static/unlisted"), "extra"),
      dir => mkdirSync(join(dir, "functions")),
      dir => mkdirSync(join(dir, "static/empty")),
      dir => rmSync(join(dir, "static/index.html")),
      dir => symlinkSync("index.html", join(dir, "static/link")),
      dir => linkSync(join(dir, "static/index.html"), join(dir, "static/other")),
    ]) {
      const dir = fixture(t, site);
      mutate(dir);
      assert.throws(() => inspect(site, dir));
    }
    for (const extra of [".hidden", "INDEX.html", "file name", "name.", "a..b"]) {
      assert.throws(() => inspect(site, fixture(t, site, { [extra]: "data" })), /unsafe/);
    }
  });

  test(site + " rejects another run, revision, environment, signer or configuration", t => {
    const sample = inspect(site, fixture(t, site));
    const env = {
      GITHUB_SHA: "a".repeat(40), GITHUB_RUN_ID: "123", GITHUB_RUN_ATTEMPT: "2",
      GITHUB_REPOSITORY: "ghostcoin-core/ghost", GITHUB_REF: "refs/heads/main",
      GITHUB_REPOSITORY_ID: "11", GITHUB_REPOSITORY_OWNER_ID: "12", GITHUB_EVENT_NAME: "push",
    };
    const repository = "https://github.com/" + env.GITHUB_REPOSITORY;
    const path = ".github/workflows/deploy-" + site + ".yml";
    const ref = env.GITHUB_REF;
    const github = { event_name: "push", repository_id: "11", repository_owner_id: "12", runner_environment: "github-hosted" };
    const job = {
      buildType: "https://actions.github.io/buildtypes/workflow/v1", internalParameters: { github },
      externalParameters: { workflow: { path, ref, repository } },
      resolvedDependencies: [{ uri: "git+" + repository + "@" + ref, digest: { gitCommit: env.GITHUB_SHA } }],
    };
    const runDetails = {
      builder: { id: repository + "/" + path + "@" + ref },
      metadata: { invocationId: repository + "/actions/runs/123/attempts/2" },
    };
    const statement = {
      _type: "https://in-toto.io/Statement/v1", predicateType: "https://slsa.dev/provenance/v1",
      predicate: { buildDefinition: job, runDetails },
      subject: Object.entries(sample.subjects).map(([name, sha256]) => ({ name, digest: { sha256 } })),
    };
    const signed = [{ verificationResult: { statement } }];
    checkRun(sample, signed, env);
    for (const name of Object.keys(env)) {
      assert.throws(() => checkRun(sample, signed, { ...env, [name]: env[name] + "1" }));
    }
    for (const other of [[], [...signed, ...signed], [{}]]) assert.throws(() => checkRun(sample, other, env));
    for (const mutate of [
      s => s.subject.pop(),
      s => s.subject.push(s.subject[0]),
      s => s.subject[1].digest.sha256 = "a".repeat(64),
      s => s.subject[0].name = "other",
      s => s.predicate.runDetails.builder.id += "x",
      s => s.predicate.buildDefinition.externalParameters.workflow.path = "other",
      s => s.predicate.buildDefinition.internalParameters.github.runner_environment = "self-hosted",
    ]) {
      const modified = structuredClone(signed);
      mutate(modified[0].verificationResult.statement);
      assert.throws(() => checkRun(sample, modified, env));
    }
  });

  test(site + " drains bounded file checks between manifests and before retrying", async t => {
    const extra = Object.fromEntries(Array.from({ length: 10 }, (_, i) => [i + ".txt", "ok"]));
    const dir = fixture(t, site, { ...extra, "index.html": "<script src='./src/app.mjs' type='module'></script>" });
    const { manifest } = inspect(site, dir);
    const headers = JSON.parse(readFileSync(join(dir, "config.json"))).routes[0].headers;
    const events = [];
    let active = 0, peak = 0, retries = 0;
    const count = await checkLive(site, dir, async url => {
      const name = new URL(url).pathname.slice(1);
      events.push([name, active]);
      peak = Math.max(peak, ++active);
      if (name !== manifest && retries === 0) {
        // A rejected header or status must also release the unread body.
        return new Response(new ReadableStream({
          async cancel() {
            await new Promise(resolve => setImmediate(resolve));
            active--;
          },
        }), { status: name === "" ? 503 : 200 });
      }
      try {
        await new Promise(resolve => setImmediate(resolve));
        return new Response(readFileSync(join(dir, "static", name || "index.html")), { headers });
      } finally {
        active--;
      }
    }, () => {
      events.push(["retry", active]);
      retries++;
    });
    assert.equal(peak, 8);
    assert.equal(active, 0);
    assert.deepEqual(events.filter(([name]) => name === manifest || name === "retry"),
      [[manifest, 0], ["retry", 0], [manifest, 0], [manifest, 0]]);
    assert.equal(events[0][0], manifest);
    assert.equal(events[9][0], "retry");
    assert.equal(events[10][0], manifest);
    assert.equal(events.at(-1)[0], manifest);
    assert.equal(events.length, 10 + count + 3);
  });

  test(site + " checks every live file, header and alias in a single bounded attempt", async t => {
    const dir = fixture(t, site);
    const { manifest } = inspect(site, dir);
    const expected = JSON.parse(readFileSync(join(dir, "config.json"))).routes[0].headers;
    const count = site === web ? 3 : 2;
    const read = name => readFileSync(join(dir, "static", name || "index.html"));
    let calls, waits;
    const probe = modify => {
      calls = []; waits = 0;
      return checkLive(site, dir, async (url, options) => {
        const name = new URL(url).pathname.slice(1);
        assert.equal(options.redirect, "error");
        assert.equal(options.cache, "no-store");
        calls.push(name);
        return modify(name) ?? new Response(read(name), { headers: expected });
      }, ms => { assert.equal(ms, 10000); waits++; });
    };
    assert.equal(await probe(name => name === manifest && waits < 2 ?
      new Response("old", { headers: expected }) : null), count);
    assert.equal(waits, 2);
    assert.equal(calls.length, count + 5);
    assert.ok(calls.includes("") && calls.includes("index.html") && calls.includes("src/app.mjs"));
    for (const failure of [
      name => name === manifest ? new Response("old", { headers: expected }) : null,
      name => name === "" ? new Response("wrong", { headers: expected }) : null,
      name => name === "src/app.mjs" ? new Response(read(name)) : null,
      name => name === "src/app.mjs" ? new Response(read(name).subarray(0, 3), { headers: expected }) : null,
      name => name === "src/app.mjs" ? new Response(read(name), { headers: expected, status: 206 }) : null,
      name => name === manifest && calls.length % (count + 3) === 0 ? new Response("old", { headers: expected }) : null,
    ]) {
      await assert.rejects(probe(failure));
      assert.equal(waits, 6);
    }
  });
}

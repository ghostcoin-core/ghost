import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { approvedVersion, guide } from "../build.mjs";
import { origins, verifyGuide } from "../check-guide.mjs";

const hash = bytes => createHash("sha256").update(bytes).digest("hex");
const config = readFileSync(new URL("../vercel/config.json", import.meta.url));
const tag = await approvedVersion();
const files = await guide(tag);

test("the reproducible guide manifest binds every served file and the route configuration", () => {
  const inventory = JSON.parse(files.get("GUIDE.json"));
  assert.equal(inventory.release, tag);
  assert.equal(inventory.config, hash(config));
  assert.deepEqual(Object.keys(inventory.files), [...files.keys()].filter(x => x !== "GUIDE.json").sort());
  for (const [file, checksum] of Object.entries(inventory.files)) assert.equal(checksum, hash(files.get(file)));
});

test("both origins must serve the guide, all its assets and refusals with their headers", async () => {
  const calls = [];
  function verify(mutate) {
    return verifyGuide(tag, async (target, options) => {
      const url = new URL(target);
      const agent = options.headers["User-Agent"];
      const name = url.pathname.slice(1) ||
        (agent.includes("PowerShell") ? "win" : agent === "Mozilla/5.0" ? "index.html" : "install.sh");
      assert.equal(options.redirect, "error");
      assert.equal(options.cache, "no-store");
      assert.equal(url.protocol, "https:");
      calls.push([url.origin, url.pathname, name]);
      const headers = { ...JSON.parse(config).routes[0].headers, "Content-Type": name === "index.html" ? "text/html" : "text/plain",
        "Vary": "User-Agent", "Cache-Control": "no-store" };
      const input = { headers, bytes: files.get(name), status: 200 };
      if (url.origin === origins[1]) mutate(input, url.pathname, name);
      return new Response(input.bytes, { headers: input.headers, status: input.status });
    });
  }
  assert.deepEqual(origins, ["https://get.specter.cash", "https://get.ghostcoin.com"]);
  const count = await verify(() => {});
  assert.equal(count, calls.length);
  assert.equal(count, 36);
  const service = readFileSync(new URL("../scripts/redeploy.sh", import.meta.url), "utf8");
  assert.ok(service.includes(`verified $1 ${count} responses from both production origins`));
  for (const origin of origins) {
    const responses = calls.filter(([site]) => site === origin);
    assert.equal(responses.length, files.size + 7);
    assert.equal(responses.filter(([, p, name]) => p === "/" && name === "install.sh").length, 3);
    assert.equal(responses.filter(([, p, name]) => p === "/" && name === "win").length, 3);
    for (const name of files.keys()) assert.ok(responses.some(([, p]) => p === "/" + name));
  }
  assert.equal(await verify((input, path) => {
    if (path === "/") input.headers.Vary = "User-Agent , Accept-Encoding";
  }), count);
  await assert.rejects(verify((input, path) => { if (path === "/") input.headers.Vary = "Accept"; }), /variation/);
  await assert.rejects(verify((input, path, name) => {
    if (path === "/" && name === "win") {
      input.headers["Content-Type"] = "text/html";
      input.bytes = files.get("index.html");
    }
  }), /response type/);
  await assert.rejects(verifyGuide("unreviewed"), /reviewed version/);
  await assert.rejects(verify((input, path) => { if (path === "/cmd") input.status = 302; }), /status/);
  await assert.rejects(verify((input, path) => { if (path === "/win") input.headers["Content-Type"] = "text/html"; }), /response type/);
  await assert.rejects(verify((input, path) => { if (path === "/") delete input.headers["Cache-Control"]; }), /caching/);
  await assert.rejects(verify((input, path) => { if (path === "/favicon.svg") delete input.headers["Content-Security-Policy"]; }), /Content-Security-Policy/);
  await assert.rejects(verify((input, path) => { if (path === "/GUIDE.json") input.bytes = input.bytes.subarray(0, 10); }), /incomplete/);
  await assert.rejects(verify((input, path, name) => {
    if (path === "/" && name === "install.sh") input.bytes = "different";
  }), /different bytes/);
  await assert.rejects(verify((input, path) => { if (path.startsWith("/fonts/")) input.bytes = "other"; }), /different bytes/);
});

test("guide checks bound concurrent requests and drain a failed batch", async () => {
  const active = new Map(origins.map(base => [base, 0]));
  const peaks = new Map();
  let started = 0;
  await assert.rejects(verifyGuide(tag, async target => {
    const { origin } = new URL(target);
    active.set(origin, active.get(origin) + 1);
    peaks.set(origin, Math.max(peaks.get(origin) ?? 0, active.get(origin)));
    const status = ++started === 1 ? 503 : 200;
    return new Response(new ReadableStream({
      async cancel() {
        await new Promise(resolve => setImmediate(resolve));
        active.set(origin, active.get(origin) - 1);
      },
    }), { status });
  }), /unexpected status/);
  assert.equal(started, 12);
  for (const origin of origins) {
    assert.equal(peaks.get(origin), 6);
    assert.equal(active.get(origin), 0);
  }
});

test("the signed inventory is verified on a protected hosted push before deployment", () => {
  const read = path => readFileSync(new URL(path, import.meta.url), "utf8");
  const ci = read("../../.github/workflows/ci.yml").split("\n  installer-guide:\n")[1].split("\n  required-files:")[0];
  const [build, sign] = ci.split("\n  attest-guide:\n");
  assert.match(build, /check-guide\.mjs manifest/);
  assert.doesNotMatch(build, /id-token: write|attestations: write/);
  assert.match(sign, /if: github\.event_name == 'push' && github\.ref == 'refs\/heads\/main'/);
  assert.match(sign, /artifact-ids: .*needs\.installer-guide\.outputs\.candidate/);
  assert.match(sign, /subject-path: guide\/GUIDE\.json/);
  assert.doesNotMatch(sign, /checkout@|run:|secrets\./);
  const deploy = read("../scripts/redeploy.sh");
  assert.match(deploy, /"\$publisher" deploy --prebuilt --prod/);
  const before = deploy.split('VERCEL_TOKEN="$vercel_token" "$publisher" deploy')[0];
  assert.match(before, /verify_provenance "\$dist\/GUIDE\.json" "\$commit"/);
  assert.match(before, /git -C "\$site" ls-remote origin refs\/heads\/main/);
  assert.match(before, /--source-ref refs\/heads\/main --source-digest "\$revision"/);
  assert.match(before, /--deny-self-hosted-runners/);
  assert.match(before, /--signer-workflow "\$SITE_REPO\/\.github\/workflows\/ci.yml"/);
});

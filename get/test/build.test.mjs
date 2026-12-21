// Check signed release data without serving it. All fixtures are local.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createPublicKey } from "node:crypto";
import { existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, relative } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { build, refusal, CMD_STUB, RELEASE_URL, releaseFromDir, releaseFromUrl, releaseUrlForEnv, WIN_STUB } from "../build.mjs";
import { FIXTURES, keyPair, makeRelease, signature } from "./support/release.mjs";

const getDir = fileURLToPath(new URL("..", import.meta.url));
const read = (path) => readFileSync(new URL(path, import.meta.url), "utf8");
const keys = keyPair();
const other = keyPair();

// The self-hosted fonts and their licence, served from dist/fonts.
const FONT_FILES = [
  "fonts/LICENSE.txt",
  "fonts/ibm-plex-mono-latin-400-normal.woff2",
  "fonts/instrument-sans-latin-400-normal.woff2",
  "fonts/instrument-sans-latin-600-normal.woff2",
];

async function buildFrom(options, publicKey = keys.publicPem) {
  const rel = makeRelease({ privateKey: keys.privateKey, ...options });
  const result = await build({ release: releaseFromDir(rel.dir), publicKey, out: rel.out }).then(
    (value) => ({ value }),
    (error) => ({ error }),
  );
  return { ...rel, ...result };
}

// A stale dist from an earlier build, which a failed build must not leave.
function staleDist(out) {
  mkdirSync(out, { recursive: true });
  writeFileSync(join(out, "install.sh"), "stale\n");
}

test("release-key.pub is the ghost-node release key, an ed25519 public key", () => {
  const pem = read("../release-key.pub");
  assert.equal(
    pem,
    "-----BEGIN PUBLIC KEY-----\nMCowBQYDK2VwAyEA/5nNW/CysxPVl+S5p5VJxi2ywNlEl3HQ1/BzHSAQZ3A=\n-----END PUBLIC KEY-----\n",
  );
  assert.equal(createPublicKey(pem).asymmetricKeyType, "ed25519");
});

test("even a fully signed release publishes only a static guide and refusal messages", async (t) => {
  const r = await buildFrom({});
  t.after(r.cleanup);
  assert.ifError(r.error);
  assert.deepEqual(r.value.checked, ["install.sh", "install.ps1", "install.cmd"]);
  assert.equal(readFileSync(join(r.out, "install.sh"), "utf8"), refusal("v1.2.3"));
  assert.equal(readFileSync(join(r.out, "win"), "utf8"), WIN_STUB);
  assert.equal(readFileSync(join(r.out, "cmd"), "utf8"), CMD_STUB);
  const html = readFileSync(join(r.out, "index.html"), "utf8");
  assert.equal(html, read("../index.html"));
  assert.ok(!existsSync(join(r.out, "src")));
  assert.equal(readFileSync(join(r.out, "style.css"), "utf8"), read("../style.css"));
  assert.equal(readFileSync(join(r.out, "favicon.svg"), "utf8"), read("../favicon.svg"));
  for (const file of FONT_FILES) {
    assert.deepEqual(readFileSync(join(r.out, file)), readFileSync(join(getDir, file)), file);
  }
  assert.ok(!existsSync(`${r.out}.partial`));
});

test("dist holds the page, its favicon and fonts, three refusal messages and a manifest", async (t) => {
  const r = await buildFrom({});
  t.after(r.cleanup);
  assert.ifError(r.error);
  const files = readdirSync(r.out, { recursive: true, withFileTypes: true })
    .filter((e) => e.isFile())
    .map((e) => relative(r.out, join(e.parentPath, e.name)))
    .toSorted();
  assert.deepEqual(files, ["GUIDE.json", "cmd", "favicon.svg", ...FONT_FILES, "index.html", "install.sh", "style.css", "win"].toSorted());
});

test("without install.ps1 and install.cmd the build succeeds and serves the same refusal messages", async (t) => {
  const r = await buildFrom({ scripts: ["install.sh"] });
  t.after(r.cleanup);
  assert.ifError(r.error);
  assert.deepEqual(r.value.checked, ["install.sh"]);
  assert.equal(readFileSync(join(r.out, "install.sh"), "utf8"), refusal("v1.2.3"));
  assert.equal(readFileSync(join(r.out, "win"), "utf8"), WIN_STUB);
  assert.equal(readFileSync(join(r.out, "cmd"), "utf8"), CMD_STUB);
  assert.equal(readFileSync(join(r.out, "index.html"), "utf8"), read("../index.html"));
});

test("the stubs fail without downloading or running an installer", () => {
  for (const stub of [WIN_STUB, CMD_STUB, refusal("v1.2.3")]) {
    assert.match(stub, /Direct installation is disabled/);
    assert.ok(stub.length < 300, "the stub is tiny");
    for (const word of ["Invoke-", "iex", "irm", "iwr", "curl", "wget", "bitsadmin", "Start-Process", "powershell", "del "]) {
      assert.ok(!stub.toLowerCase().includes(word.toLowerCase()), `the stub runs ${word}`);
    }
  }
  assert.match(refusal("v1.2.3"), /\nexit 1\n$/);
  // PowerShell: a throw fails the command without closing
  // the window the way exit would.
  assert.match(WIN_STUB, /^throw '/m);
  assert.doesNotMatch(WIN_STUB, /\bexit\b/);
  assert.match(CMD_STUB, /^@echo off\r\n/);
  assert.match(CMD_STUB, /\r\nexit \/b 1\r\n$/);
});

test("a Windows script without its signature is served as the stub", async (t) => {
  const r = await buildFrom({ sigs: { "install.ps1": null } });
  t.after(r.cleanup);
  assert.ifError(r.error);
  assert.deepEqual(r.value.checked, ["install.sh", "install.cmd"]);
  assert.equal(readFileSync(join(r.out, "win"), "utf8"), WIN_STUB);
  assert.equal(readFileSync(join(r.out, "cmd"), "utf8"), CMD_STUB);
});

const failures = [
  ["install.sh is missing", { scripts: ["install.ps1", "install.cmd"] }, /install\.sh: not in the release/],
  ["install.sh has no signature", { sigs: { "install.sh": null } }, /install\.sh: no signature/],
  ["install.sh is signed by another key", { sigs: { "install.sh": signature(other.privateKey, FIXTURES["install.sh"]) } }, /install\.sh: the signature does not verify/],
  ["install.sh's signature is of other bytes", { sigs: { "install.sh": signature(keys.privateKey, "echo something else\n") } }, /install\.sh: the signature does not verify/],
  ["install.sh's signature is not 64 bytes", { sigs: { "install.sh": signature(keys.privateKey, FIXTURES["install.sh"]).subarray(0, 63) } }, /install\.sh: the signature does not verify/],
  ["install.ps1's signature is bad", { sigs: { "install.ps1": signature(other.privateKey, FIXTURES["install.ps1"]) } }, /install\.ps1: the signature does not verify/],
  ["install.cmd's signature is bad", { sigs: { "install.cmd": signature(other.privateKey, FIXTURES["install.cmd"]) } }, /install\.cmd: the signature does not verify/],
];

for (const [name, options, message] of failures) {
  test(`the build fails and leaves no dist when ${name}`, async (t) => {
    const rel = makeRelease({ privateKey: keys.privateKey, ...options });
    t.after(rel.cleanup);
    staleDist(rel.out);
    await assert.rejects(build({ release: releaseFromDir(rel.dir), publicKey: keys.publicPem, out: rel.out }), message);
    assert.ok(!existsSync(rel.out), "no dist is left");
    assert.ok(!existsSync(`${rel.out}.partial`), "no partial dist is left");
  });
}

test("a release signed with a key other than the one given fails", async (t) => {
  const r = await buildFrom({}, other.publicPem);
  t.after(r.cleanup);
  assert.match(r.error?.message ?? "", /install\.sh: the signature does not verify/);
  assert.ok(!existsSync(r.out));
});

function runCli(releaseDir, out) {
  return spawnSync(process.execPath, [join(getDir, "build.mjs"), out], {
    env: { ...process.env, GET_RELEASE_DIR: releaseDir },
    encoding: "utf8",
  });
}

test("the build command checks against release-key.pub and exits non-zero with no dist on a foreign signature", (t) => {
  // Signed with the test's key, not the release key's.
  const rel = makeRelease({ privateKey: keys.privateKey });
  t.after(rel.cleanup);
  staleDist(rel.out);
  const run = runCli(rel.dir, rel.out);
  assert.notEqual(run.status, 0, run.stdout);
  assert.match(run.stderr, /install\.sh: the signature does not verify/);
  assert.ok(!existsSync(rel.out));
});

test("the build command exits non-zero with no dist when install.sh is missing", (t) => {
  const rel = makeRelease({ privateKey: keys.privateKey, scripts: [] });
  t.after(rel.cleanup);
  const run = runCli(rel.dir, rel.out);
  assert.notEqual(run.status, 0, run.stdout);
  assert.match(run.stderr, /install\.sh: not in the release/);
  assert.ok(!existsSync(rel.out));
});

// A fake fetch over the fixture files, recording every URL asked for.
function fakeFetch(files, status = {}) {
  const asked = [];
  const fetchImpl = async (url) => {
    asked.push(url);
    const name = url.slice(url.lastIndexOf("/") + 1);
    if (status[name]) return new Response("error", { status: status[name] });
    if (!(name in files)) return new Response("Not Found", { status: 404 });
    return new Response(files[name], { status: 200 });
  };
  return { asked, fetchImpl };
}

test("without GET_RELEASE_DIR the scripts come from the latest release's download URLs only", async (t) => {
  assert.equal(RELEASE_URL, "https://github.com/ghostcoin-core/ghost-node/releases/latest/download");
  const files = {
    "install.sh": FIXTURES["install.sh"],
    "install.sh.sig": signature(keys.privateKey, FIXTURES["install.sh"]),
  };
  const { asked, fetchImpl } = fakeFetch(files);
  const rel = makeRelease({ privateKey: keys.privateKey, scripts: [] });
  t.after(rel.cleanup);
  const { checked } = await build({ release: releaseFromUrl(RELEASE_URL, fetchImpl), publicKey: keys.publicPem, out: rel.out });
  assert.deepEqual(checked, ["install.sh"]);
  assert.equal(readFileSync(join(rel.out, "install.sh"), "utf8"), refusal("v1.2.3"));
  assert.equal(readFileSync(join(rel.out, "win"), "utf8"), WIN_STUB);
  assert.deepEqual(
    asked.toSorted(),
    ["install.cmd", "install.cmd.sig", "install.ps1", "install.ps1.sig", "install.sh", "install.sh.sig"].map((n) => `${RELEASE_URL}/${n}`),
  );
});

test("a download error other than not found stops the build rather than serving a stub", async (t) => {
  const files = {
    "install.sh": FIXTURES["install.sh"],
    "install.sh.sig": signature(keys.privateKey, FIXTURES["install.sh"]),
  };
  const { fetchImpl } = fakeFetch(files, { "install.ps1": 503 });
  const rel = makeRelease({ privateKey: keys.privateKey, scripts: [] });
  t.after(rel.cleanup);
  await assert.rejects(
    build({ release: releaseFromUrl(RELEASE_URL, fetchImpl), publicKey: keys.publicPem, out: rel.out }),
    /install\.ps1: HTTP 503/,
  );
  assert.ok(!existsSync(rel.out));
  assert.throws(() => releaseFromUrl("http://github.com/x"), /must be https/);
});

test("the build reads no branch and no raw file host", () => {
  const source = read("../build.mjs");
  for (const word of ["raw.github" + "usercontent.com", "/bl" + "ob/", "/ra" + "w/", "refs/heads", "/main", "/master", "api.github.com"]) {
    assert.ok(!source.includes(word), `build.mjs mentions ${word}`);
  }
  const urls = [...source.matchAll(/https:\/\/[^\s"'`]+/g)].map((m) => m[0]);
  for (const url of urls) {
    assert.ok(
      url === RELEASE_URL || url.startsWith("https://get.specter.cash"),
      `build.mjs names ${url}`,
    );
  }
});

test("releaseUrlForEnv accepts exact GitHub release download URLs and refuses branches or other hosts", () => {
  assert.equal(releaseUrlForEnv(""), RELEASE_URL);
  assert.equal(
    releaseUrlForEnv("https://github.com/ghostcoin-core/ghost-node/releases/download/v0.2.0/"),
    "https://github.com/ghostcoin-core/ghost-node/releases/download/v0.2.0",
  );
  assert.equal(releaseUrlForEnv(RELEASE_URL), RELEASE_URL);
  for (const bad of [
    "http://github.com/ghostcoin-core/ghost-node/releases/download/v0.2.0",
    "https://evil.example/ghostcoin-core/ghost-node/releases/download/v0.2.0",
    "https://github.com/ghostcoin-core/ghost-node/raw/main/install",
    "https://github.com/other/example/releases/download/v0.2.0",
    "https://github.com/ghostcoin-core/ghost-node/releases/download/v0.2.0?other",
    "https://github.com/ghostcoin-core/ghost-node/releases/download/v0.2.0#extra",
    "https://github.com/ghostcoin-core/ghost-node/releases/download/v0.2.0/extra",
  ]) {
    assert.throws(() => releaseUrlForEnv(bad), /release URL/, bad);
  }
});

test("build refuses symlinks inside pageDir", async (t) => {
  const rel = makeRelease({ privateKey: keys.privateKey });
  const fakePage = mkdtempSync(join(tmpdir(), "ghost-get-pagedir-"));
  t.after(() => {
    rel.cleanup();
    rmSync(fakePage, { recursive: true, force: true });
  });
  mkdirSync(join(fakePage, "src"), { recursive: true });
  mkdirSync(join(fakePage, "fonts"), { recursive: true });
  symlinkSync(join(getDir, "index.html"), join(fakePage, "index.html"));
  await assert.rejects(
    build({ release: releaseFromDir(rel.dir), publicKey: keys.publicPem, out: rel.out, pageDir: fakePage }),
    /refusing non-regular file/,
  );
  assert.ok(!existsSync(rel.out));
});

test("a changed page, linked folder or font in a separate checkout cannot override trusted files", async t => {
  const rel = makeRelease({ privateKey: keys.privateKey });
  t.after(rel.cleanup);
  const pageDir = mkdtempSync(join(tmpdir(), "guide-"));
  t.after(() => rmSync(pageDir, { recursive: true, force: true }));
  mkdirSync(join(pageDir, "fonts"));
  const files = ["index.html", "style.css", "favicon.svg", ...FONT_FILES];
  for (const file of files) writeFileSync(join(pageDir, file), readFileSync(join(getDir, file)));
  writeFileSync(join(pageDir, "fonts/unlisted"), "ignored");
  writeFileSync(join(pageDir, "unlisted.js"), "ignored");
  const check = () => build({ release: releaseFromDir(rel.dir), publicKey: keys.publicPem, out: rel.out, pageDir });
  await check();
  for (const name of ["unlisted.js", "fonts/unlisted"]) assert.ok(!existsSync(join(rel.out, name)));
  for (const file of files) {
    writeFileSync(join(pageDir, file), "changed");
    await assert.rejects(check(), /differs from the locally approved/);
    assert.ok(!existsSync(rel.out));
    writeFileSync(join(pageDir, file), readFileSync(join(getDir, file)));
  }
  rmSync(join(pageDir, "fonts"), { recursive: true });
  symlinkSync(join(getDir, "fonts"), join(pageDir, "fonts"));
  await assert.rejects(check(), /linked page directory/);
});

test("only an exact signed version can enter the refusal comment", async t => {
  for (const tag of ["v0.0.0", "v01.2.3", "v1.2.3\nexit 0", "v1.2.3#extra", "build-3"]) {
    assert.throws(() => refusal(tag));
  }
  const rel = makeRelease({ privateKey: keys.privateKey });
  t.after(rel.cleanup);
  const data = FIXTURES["install.sh"];
  for (const script of [data + data, "no version", data.replace("v1.2.3", "v1.2.3/extra")]) {
    writeFileSync(join(rel.dir, "install.sh"), script);
    writeFileSync(join(rel.dir, "install.sh.sig"), signature(keys.privateKey, script));
    await assert.rejects(build({ release: releaseFromDir(rel.dir), publicKey: keys.publicPem, out: rel.out }),
      /release URL|release version/);
    assert.ok(!existsSync(rel.out));
  }
  const { fetchImpl } = fakeFetch({ "install.sh": data, "install.sh.sig": signature(keys.privateKey, data) });
  const release = releaseFromUrl(RELEASE_URL.replace("latest/download", "download/v2.0.0"), fetchImpl);
  await assert.rejects(build({ release, publicKey: keys.publicPem, out: rel.out }), /version does not match/);
  assert.ok(!existsSync(rel.out));
});

test("signed release metadata still requires a matching local review", async t => {
  const rel = makeRelease({ privateKey: keys.privateKey });
  t.after(rel.cleanup);
  await assert.rejects(build({
    release: releaseFromDir(rel.dir), publicKey: keys.publicPem, out: rel.out, expectedTag: "v1.2.4",
  }), /lacks a reviewed guide/);
  assert.ok(!existsSync(rel.out));
});

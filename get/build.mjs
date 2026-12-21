// An approved static guide and refusal messages for retired script paths.
// Read signed release assets as data only. Only the validated version label
// reaches the site, inside a comment. No release code is published here.

import { createHash, createPublicKey, verify } from "node:crypto";
import { lstat, mkdir, readFile, rename, rm, writeFile } from "node:fs/promises";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
export const RELEASE_URL = "https://github.com/ghostcoin-core/ghost-node/releases/latest/download";
const directory = RELEASE_URL.replace("latest/download", "download/");
const version = /^v(?:0|[1-9]\d{0,2})\.(?:0|[1-9]\d{0,2})\.(?:0|[1-9]\d{0,2})$/;

function validTag(tag) {
  return typeof tag === "string" && version.test(tag) && tag !== "v0.0.0";
}

// Even a correctly signed online release cannot enable direct execution.
// The shell response is also readable by the existing release-tag check.
export function refusal(tag) {
  if (!validTag(tag)) throw new Error("invalid release version");
  return "# " + directory + tag + "/install.sh\n" +
    "printf '%s\\n' 'Direct installation is disabled. Open https://get.specter.cash in a browser for verification instructions.' >&2\n" +
    "exit 1\n";
}

export const WIN_STUB = "throw 'Direct installation is disabled. Windows installation is unavailable.'\r\n";
export const CMD_STUB = "@echo off\r\necho Direct installation is disabled. Windows installation is unavailable.\r\nexit /b 1\r\n";
export const PAGE_FILES = [
  "index.html", "style.css", "favicon.svg", "fonts/LICENSE.txt",
  "fonts/ibm-plex-mono-latin-400-normal.woff2", "fonts/instrument-sans-latin-400-normal.woff2",
  "fonts/instrument-sans-latin-600-normal.woff2",
];

// A release read from a local folder. A file that is not there is null.
export function releaseFromDir(dir) {
  return {
    where: dir,
    async get(name) {
      try {
        return new Uint8Array(await readFile(join(dir, name)));
      } catch (err) {
        if (err.code === "ENOENT") return null;
        throw err;
      }
    },
  };
}

// The latest release's assets over HTTPS. A 404 is a file that is not
// there; any other failure stops the build.
export function releaseFromUrl(base = RELEASE_URL, fetchImpl = globalThis.fetch) {
  if (!base.startsWith("https://")) throw new Error(`the release URL must be https: ${base}`);
  return {
    where: base,
    async get(name) {
      const url = `${base}/${name}`;
      const res = await fetchImpl(url, { redirect: "follow", signal: AbortSignal.timeout(60_000) });
      if (res.status === 404) return null;
      if (!res.ok) throw new Error(`${url}: HTTP ${res.status}`);
      return new Uint8Array(await res.arrayBuffer());
    },
  };
}

export function loadPublicKey(pem) {
  const key = createPublicKey(pem);
  if (key.asymmetricKeyType !== "ed25519") {
    throw new Error(`the release key is ${key.asymmetricKeyType}, not ed25519`);
  }
  return key;
}

// True when sig is the release key's signature of data. A signature that is
// not 64 bytes is a bad one.
export function signedBy(key, data, sig) {
  if (sig.length !== 64) return false;
  return verify(null, data, key, sig);
}

export function releaseUrlForEnv(raw) {
  if (!raw) return RELEASE_URL;
  const url = raw.replace(/\/+$/, "");
  if (url === RELEASE_URL || (url.startsWith(directory) && validTag(url.slice(directory.length)))) return url;
  throw new Error("expected the node release URL or an exact numbered version");
}

// Read only a fixed set of paths. No file in the incoming checkout can
// modify the locally approved guide or add a route, even with a valid tag.
async function regular(root, file) {
  const path = join(root, file);
  const stat = await lstat(path);
  if (!stat.isFile() || stat.nlink !== 1 || stat.size > 1024 * 1024) {
    throw new Error("refusing non-regular file or excessive size for " + file);
  }
  return readFile(path);
}

export async function approvedVersion() {
  const raw = (await regular(here, "guide-version")).toString("utf8");
  const tag = raw.trim();
  if (!validTag(tag) || raw !== tag + "\n") throw new Error("invalid approved guide version");
  return tag;
}

export async function guide(tag, pageDir = here) {
  const files = new Map();
  for (const base of new Set([here, pageDir])) {
    for (const part of [base, join(base, "fonts")]) {
      if (!(await lstat(part)).isDirectory()) throw new Error("refusing linked page directory");
    }
  }
  for (const file of PAGE_FILES) {
    const approved = await regular(here, file);
    if (pageDir !== here && !approved.equals(await regular(pageDir, file))) {
      throw new Error("page differs from the locally approved copy of " + file);
    }
    files.set(file, approved);
  }
  files.set("install.sh", Buffer.from(refusal(tag)));
  files.set("win", Buffer.from(WIN_STUB));
  files.set("cmd", Buffer.from(CMD_STUB));
  const hash = data => createHash("sha256").update(data).digest("hex");
  const inventory = {
    release: tag,
    config: hash(await regular(here, "vercel/config.json")),
    files: Object.fromEntries([...files.keys()].sort().map(name => [name, hash(files.get(name))])),
  };
  files.set("GUIDE.json", Buffer.from(JSON.stringify(inventory, null, 2) + "\n"));
  return files;
}

// Take the version only from the authenticated release URL assignment.
// Do not interpret shell or allow any other text from the script through.
function signedVersion(data) {
  const prefix = "release_url=${GHOST_RELEASE_URL:-" + directory;
  const matches = Buffer.from(data).toString("utf8").split("\n").filter(line => line.startsWith("release_url="));
  const [line] = matches;
  if (matches.length !== 1 || !line.startsWith(prefix) || !line.endsWith("}")) throw new Error("missing exact release URL");
  const tag = line.slice(prefix.length, -1);
  if (!validTag(tag)) throw new Error("invalid release version");
  return tag;
}

export async function build({ release, publicKey, out, pageDir = here, expectedTag, log = () => {} }) {
  const staging = out + ".partial";
  try {
    const key = typeof publicKey === "string" ? loadPublicKey(publicKey) : publicKey;
    const checked = [];
    let tag;
    for (const name of ["install.sh", "install.ps1", "install.cmd"]) {
      const data = await release.get(name);
      const sig = await release.get(name + ".sig");
      if (data && sig) {
        if (!signedBy(key, data, sig)) throw new Error(name + ": the signature does not verify against the release key");
        if (name === "install.sh") tag = signedVersion(data);
        checked.push(name);
      } else if (name === "install.sh") {
        throw new Error(name + ": " + (data ? "no signature" : "not") + " in the release");
      }
    }
    if (release.where.startsWith(directory) && release.where !== directory + tag) throw new Error("version does not match requested release");
    if (expectedTag !== undefined && tag !== expectedTag) throw new Error("release lacks a reviewed guide");
    const files = await guide(tag, pageDir);
    await rm(staging, { recursive: true, force: true });
    await mkdir(join(staging, "fonts"), { recursive: true });
    for (const [name, data] of files) await writeFile(join(staging, name), data);
    await rm(out, { recursive: true, force: true });
    await rename(staging, out);
    log("Checked release " + tag + " and the locally approved guide");
    return { tag, checked };
  } catch (err) {
    await rm(staging, { recursive: true, force: true });
    await rm(out, { recursive: true, force: true });
    throw err;
  }
}

async function main() {
  const out = process.argv[2] ? resolve(process.argv[2]) : join(here, "dist");
  const pageDir = process.env.GET_PAGE_DIR ? resolve(process.env.GET_PAGE_DIR) : here;
  const keyFile = process.env.GET_RELEASE_KEY_FILE ? resolve(process.env.GET_RELEASE_KEY_FILE) : join(here, "release-key.pub");
  const dir = process.env.GET_RELEASE_DIR;
  try {
    const release = dir ? releaseFromDir(resolve(dir)) : releaseFromUrl(releaseUrlForEnv(process.env.GET_RELEASE_URL));
    const publicKey = await readFile(keyFile, "utf8");
    await build({ release, publicKey, out, pageDir, expectedTag: await approvedVersion(), log: (line) => console.log(line) });
    console.log("built verification guide", out);
  } catch (err) {
    await rm(out, { recursive: true, force: true });
    console.error(`get build failed: ${err.message}`);
    process.exitCode = 1;
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) {
  await main();
}

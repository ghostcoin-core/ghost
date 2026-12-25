// Reconstruct the approved bytes from the local release guide, without
// trusting data or code from the public web servers.
import { readFile } from "node:fs/promises";
import { pathToFileURL } from "node:url";
import { approvedVersion, guide } from "./build.mjs";

export const origins = ["https://get.specter.cash", "https://get.ghostcoin.com"];

export async function verifyGuide(tag, request = fetch) {
  if (tag !== await approvedVersion()) throw new Error("release differs from the reviewed version");
  const files = await guide(tag);
  const config = JSON.parse(await readFile(new URL("./vercel/config.json", import.meta.url)));
  const checks = [...files.keys()].map(name => [name, name, "Mozilla/5.0"]);
  checks.push(["", "index.html", "Mozilla/5.0"], ["", "install.sh", "curl/8.0"],
    ["", "install.sh", "Wget/1.22"], ["", "install.sh", "wget2/2.1.0"],
    ["", "win", "PowerShell/7.4"], ["", "win", "Mozilla/5.0 PowerShell/7.4.6"],
    ["", "win", "Mozilla/5.0 WindowsPowerShell/5.1"]);
  async function check(base, [path, name, agent]) {
    const res = await request(base + "/" + path, {
      headers: { "User-Agent": agent }, cache: "no-store", redirect: "error", signal: AbortSignal.timeout(12000),
    });
    try {
      if (res.status !== 200) throw new Error("unexpected status for " + name);
      for (const [header, value] of Object.entries(config.routes[0].headers)) {
        if (res.headers.get(header) !== value) throw new Error("unexpected " + header + " for " + name);
      }
      if (path === "" && !res.headers.get("vary")?.toLowerCase().split(",").some(token => token.trim() === "user-agent")) {
        throw new Error("missing root user-agent variation");
      }
      const retired = ["install.sh", "win", "cmd"].includes(name);
      if ((path === "" || retired) && res.headers.get("cache-control") !== "no-store") {
        throw new Error("unexpected caching of " + name);
      }
      if (retired && !/^text\/plain(?:;|$)/i.test(res.headers.get("content-type"))) {
        throw new Error("unexpected response type for " + name);
      }
      if (name === "index.html" && !/^text\/html(?:;|$)/i.test(res.headers.get("content-type"))) {
        throw new Error("unexpected guide type");
      }
    } catch (error) {
      // Validation failed before the body iterator could close the stream.
      await res.body?.cancel().catch(() => {});
      throw error;
    }
    const expected = files.get(name);
    let at = 0;
    for await (const chunk of res.body) {
      if (!expected.subarray(at, at + chunk.length).equals(chunk)) throw new Error("different bytes for " + name);
      at += chunk.length;
    }
    if (at !== expected.length) throw new Error("incomplete " + name);
  }

  // Keep at most six requests per origin in flight, including body reads.
  const batchSize = 6;
  for (let i = 0; i < checks.length; i += batchSize) {
    const batch = checks.slice(i, i + batchSize);
    const results = await Promise.allSettled(origins.flatMap(base => batch.map(row => check(base, row))));
    const failure = results.find(result => result.status === "rejected");
    if (failure) throw failure.reason;
  }
  return origins.length * checks.length;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [, , action, tag] = process.argv;
  if (action === "manifest" && !tag) {
    const files = await guide(await approvedVersion());
    process.stdout.write(files.get("GUIDE.json"));
  } else if (action === "live" && tag) {
    const count = await verifyGuide(tag);
    console.log("verified", tag, count, "responses from both production origins");
  } else {
    throw new Error("expected manifest or live VERSION");
  }
}

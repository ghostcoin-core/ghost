// Probe the production origin, including /, from the exact local inventory.
// A deployment is successful only if every file and required header agrees.
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { setTimeout as wait } from "node:timers/promises";
import { pathToFileURL } from "node:url";
import { inspect } from "./check-site.mjs";

const origins = { webapp: "https://app.specter.cash", wallet: "https://wallet.specter.cash" };

export async function checkLive(site, dir, request = fetch, pause = wait) {
  const { manifest } = inspect(site, dir);
  const headers = JSON.parse(readFileSync(join(dir, "config.json"))).routes[0].headers;
  const file = name => readFileSync(join(dir, "static", name || "index.html"));
  const contents = file(manifest);
  const names = site === "wallet" ? Object.keys(JSON.parse(contents).files) :
    contents.toString().trimEnd().split("\n").map(row => row.slice(66));
  const entries = new Set(names);
  if (site === "webapp") {
    const imports = new Set();
    let appEntry = false;
    const page = file("").toString().replace(/<!--[\s\S]*?(?:-->|$)/g, "");
    for (const [tag] of page.matchAll(/<script\b[^>]*>/gi)) {
      const name = /\ssrc\s*=\s*(["'])(?:\.\/)?(src\/[\w.-]+\.mjs)\1/i.exec(tag)?.[2];
      if (!name) continue;
      imports.add(name);
      if (name === "src/app.mjs" && /\stype\s*=\s*(["'])module\1/i.test(tag)) appEntry = true;
    }
    if (!appEntry) throw new Error("missing app entry in index.html");
    for (const name of names.filter(x => /^src\/[\w.-]+\.mjs$/.test(x))) {
      for (const [, target] of file(name).toString().matchAll(/["']\.\/([\w.-]+\.mjs)["']/g)) imports.add("src/" + target);
    }
    if ([...imports].some(name => !entries.has(name))) throw new Error("missing module import");
  }
  async function check(name) {
    const expected = file(name);
    const response = await request(origins[site] + "/" + name, {
      cache: "no-store", redirect: "error", signal: AbortSignal.timeout(30000),
    });
    try {
      if (response.status !== 200) throw new Error("unexpected HTTP status for /" + name);
      for (const [header, value] of Object.entries(headers)) {
        if (response.headers.get(header) !== value) throw new Error("unexpected " + header + " for /" + name);
      }
    } catch (error) {
      // Release the unread body before the next attempt starts.
      await response.body?.cancel().catch(() => {});
      throw error;
    }
    let at = 0;
    for await (const data of response.body) {
      if (!expected.subarray(at, at + data.length).equals(data)) throw new Error("unexpected bytes for /" + name);
      at += data.length;
    }
    if (at !== expected.length) throw new Error("truncated response for /" + name);
  }
  // Never mix a successful check from one attempt with another response set.
  for (let attempt = 1; ; attempt++) {
    try {
      await check(manifest);
      // Keep the manifest reads as barriers. Drain each batch, even on
      // failure, so no file check can outlive its attempt.
      const paths = ["", ...names];
      const batchSize = 8;
      for (let i = 0; i < paths.length; i += batchSize) {
        const results = await Promise.allSettled(paths.slice(i, i + batchSize).map(check));
        const failure = results.find(result => result.status === "rejected");
        if (failure) throw failure.reason;
      }
      await check(manifest);
      return names.length;
    } catch (error) {
      if (attempt === 7) throw error;
      await pause(10000);
    }
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [, , site, directory] = process.argv;
  console.log(site, "matches the attested build and serving headers for", await checkLive(site, directory), "files");
}

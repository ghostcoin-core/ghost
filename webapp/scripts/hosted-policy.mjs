// Generate the public site's two copies of the same policy from the RPC
// settings. A self-hosted build can still use a node supplied by its owner.
import { readFileSync, writeFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { DEFAULT_ENDPOINT, PUBLIC_ENDPOINTS } from "../src/rpc.mjs";

const template = "connect-src 'self' http: https:";
export const hostedEndpoints = Object.freeze([DEFAULT_ENDPOINT, ...PUBLIC_ENDPOINTS]);

export function hostedPolicy(text) {
  if (text.split(template).length !== 2 || text.split("connect-src ").length !== 2) {
    throw new Error("expected exactly one connection policy");
  }
  for (const address of hostedEndpoints) {
    const url = new URL(address);
    if ((address === DEFAULT_ENDPOINT ? url.hostname !== "127.0.0.1" : url.protocol !== "https:") ||
        /[\s;'*?#]/.test(address) || url.username || url.password) {
      throw new Error("invalid hosted RPC policy");
    }
  }
  return text.replace(template, "connect-src 'self' " + hostedEndpoints.join(" "));
}

export function hostedPage(html) {
  const root = '<html lang="en">';
  if (html.split(root).length !== 2) throw new Error("expected one page root");
  return hostedPolicy(html).replace(root, '<html lang="en" data-hosted-rpc>');
}

export function hostedConfig() {
  const config = JSON.parse(readFileSync(new URL("../vercel/config.json", import.meta.url), "utf8"));
  const headers = config.routes[0].headers;
  headers["Content-Security-Policy"] = hostedPolicy(headers["Content-Security-Policy"]);
  return config;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (process.argv[2] === "--page" && process.argv.length === 4) {
    const file = process.argv[3];
    writeFileSync(file, hostedPage(readFileSync(file, "utf8")));
  } else if (process.argv[2] === "--config" && process.argv.length === 3) {
    console.log(JSON.stringify(hostedConfig(), null, 2));
  } else {
    throw new Error("expected --page FILE or --config");
  }
}

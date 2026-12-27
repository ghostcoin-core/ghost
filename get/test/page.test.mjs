import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

const read = path => readFileSync(new URL(path, import.meta.url), "utf8");
const page = read("../index.html");

test("source comes first and no old installer is linked", () => {
  const primary = page.slice(0, page.indexOf('<section class="verify"'));
  assert.match(primary, /Official installers are deferred/);
  assert.match(primary, /Mainnet has no launch date/);
  assert.match(primary, /Check the full commit through an independent channel/);
  assert.match(primary, /signed source record/);
  assert.match(primary, /separate operator’s build/);
  assert.match(primary, /ghost-node\/blob\/main\/docs\/source\.md/);
  assert.doesNotMatch(primary, /install\.sh|<code>/);
  assert.doesNotMatch(page, /ghost-node\/releases/);
});

test("the guide explains independent authentication before any local check", () => {
  const intro = page.slice(0, page.indexOf("<code>"));
  for (const text of [
    "Public test network", "Test coins have no value", "may reset", "Version 0.2.0 lacks the required approvals",
    "One maintainer can control all three offline keys", "You choose which version to run",
    "updates are manual by default", "Pause the old schedule",
    "trusted copy", "update-root.pub", "SHA-256", "independent channel",
    "install.sh.sig", "install.sh.root.sig", "fresh private folder",
  ]) assert.ok(intro.includes(text), text);
  assert.match(page, /the release signature and both offline approvals/);
  assert.doesNotMatch(page, /online signature|independently approved release/i);
  assert.match(page, /If any check fails, stop/);
  assert.match(page, /Windows installation is unavailable/);
  assert.match(page, /start mining/);
  const commands = [...page.matchAll(/<code>(.*?)<\/code>/gs)].map(match => match[1]);
  assert.deepEqual(commands, ['./ghost-verify --verified-installer update-root.pub "$BUILD" "$SHA256" install.sh &gt; checked.sh']);
  assert.doesNotMatch(page, /curl |wget |GHOST_MINE_TO|irm |iex |\.\/install\.sh/i);
});

test("the guide has no executable content, input fields or external subresources", () => {
  assert.doesNotMatch(page, /<script|<form|<input|<button|<iframe|<object|<embed|<style|\s(?:style|on\w+)=/i);
  assert.match(page, /script-src 'none'; connect-src 'none'/);
  const links = [...page.matchAll(/<(?:link|a)\s[^>]+?href="([^"]+)"|<a href="([^"]+)"/g)]
    .map(m => m[1] ?? m[2]).sort();
  assert.deepEqual(links, [
    "/favicon.svg", "/style.css",
    "https://github.com/ghostcoin-core/ghost-node/blob/main/docs/emergency-release.md",
    "https://github.com/ghostcoin-core/ghost-node/blob/main/docs/source.md",
  ]);
  assert.doesNotMatch(read("../style.css"), /@import|https?:|data:/i);
});

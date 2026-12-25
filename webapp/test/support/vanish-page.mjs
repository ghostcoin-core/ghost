import assert from "node:assert/strict";

import { formatGhost, parseGhost } from "../../src/chain.mjs";
import { DEFAULT_COMMIT_ENTRY, MAX_COMMIT_FEE, WALLET_APPROVAL, normalKey, wrongWords } from "../../src/flow.mjs";
import { createDocument } from "./dom.mjs";

export async function until(what, ready, ms = 120_000) {
  const end = Date.now() + ms;
  while (!ready()) {
    if (Date.now() > end) assert.fail(`timed out waiting for ${what}`);
    await new Promise((resolve) => setTimeout(resolve, 5));
  }
}

export function runVanishPage(source, document, window, createFlow, normalize, commitEntry, maxCommitFee) {
  const body = source.replace(/^import .*;$/gm, "");
  const names = ["document", "window", "navigator", "setInterval", "formatGhost", "parseGhost", "createFlow", "normalKey"];
  const more = ["wrongWords", "DEFAULT_COMMIT_ENTRY", "MAX_COMMIT_FEE", "WALLET_APPROVAL", "DEFAULT_ENDPOINT", "browserProver", "downloadKeyImage"];
  const local = ["createHeaderStore", "INSTALL_LINES", "INSTALL_SITE", "probeLocalNode", "systemOf"];
  new Function(...names, ...more, ...local, body)(
    document,
    window,
    { clipboard: { writeText: async () => {} } },
    () => 0,
    formatGhost,
    parseGhost,
    createFlow,
    normalize,
    wrongWords,
    commitEntry,
    maxCommitFee,
    WALLET_APPROVAL,
    "http://127.0.0.1:8545",
    () => ({}),
    async () => {},
    // No header store, and a look for a local node that finds none without
    // reaching the network.
    () => null,
    { Linux: "" },
    "",
    async () => false,
    () => "Linux",
  );
}

// Starts app.mjs on a stand-in page whose flow is the real one, made by
// `make` against the node stand-in. Returns the page and that flow.
export function startVanishPage(source, tags, Element, make) {
  const { document, elements } = createDocument(Element, tags);
  const window = new Element("window");
  const $ = (id) => document.getElementById(id);
  const visible = () => ["form", "key", "check", "waiting", "done", "after"].filter((s) => !$(`vanish-${s}`).hidden);
  let flow = null;
  // The page stays on the fake node: no public test node is asked.
  const pageFlow = ({ onChange }) => {
    flow = make(onChange);
    flow.usePublicNode = async () => null;
    return flow;
  };
  runVanishPage(source, document, window, pageFlow, normalKey, DEFAULT_COMMIT_ENTRY, MAX_COMMIT_FEE);
  return { $, visible, flow, elements };
}

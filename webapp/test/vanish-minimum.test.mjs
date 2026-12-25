// The smallest Vanish (spec 07, section 5, "The smallest Vanish"): the page
// refuses a Vanish under MIN_VANISH_FEES Summon fees for the next block,
// from the endpoint's tip header alone. The flow runs against the node
// stand-in, whose fee is written apart from the app's; then app.mjs runs on a
// small stand-in page over that same real flow, so the refusal is the line
// the user sees, and nothing is sent.

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";

import { MIN_VANISH_FEES, formatGhost, minVanishFor } from "../src/chain.mjs";
import { DEFAULT_COMMIT_ENTRY, createFlow } from "../src/flow.mjs";
import { TEST_WALLET_ADDRESS, loadModule, nodeProver, testConnector } from "./support/env.mjs";
import { startFakeNode } from "./support/fake-node.mjs";
import { elementClass } from "./support/dom.mjs";
import { startVanishPage, until } from "./support/vanish-page.mjs";

const GHOST = 10n ** 18n;
const GWEI = 10n ** 9n;
const HALF_FULL = { gasUsed: 15_000_000n, gasLimit: 30_000_000n };

const html = readFileSync(new URL("../index.html", import.meta.url), "utf8");
const source = readFileSync(new URL("../src/app.mjs", import.meta.url), "utf8");

// A flow on the node stand-in. `prover` defaults to one that fails any
// request: the minimum needs none.
async function setUp({ prover = null } = {}) {
  const ghost = await loadModule();
  const node = await startFakeNode({ ghost, commitEntry: DEFAULT_COMMIT_ENTRY });
  node.fund(TEST_WALLET_ADDRESS, 100n * GHOST);
  const ops = [];
  const worker = prover ?? {
    request: async (op) => {
      ops.push(op);
      throw new Error(`no worker request expected, got ${op}`);
    },
    terminate() {},
  };
  const make = (onChange = () => {}) =>
    createFlow({
      prover: worker,
      endpoint: node.url,
      commitEntry: DEFAULT_COMMIT_ENTRY,
      networks: node.networks(),
      pollMs: 5,
      sleep: async () => node.mine(),
      onChange,
    });
  const done = async () => {
    worker.terminate();
    await node.close();
  };
  return { node, make, ops, done };
}

test("the Vanish minimum is four Summon fees", async () => {
  assert.equal(MIN_VANISH_FEES, 4n);
  // Spec 07, section 5's rule at b_ref 1 gwei, four of spec 10's version 2
  // ordinary fees of 32,937,268,942,836,272 wei (spec 07's own worked number
  // is version 1's).
  assert.equal(minVanishFor({ baseFee: GWEI, ...HALF_FULL }), 4n * 32_937_268_942_836_272n);
  // The next block's base fee, not the tip's: a full tip raises it 12.5%.
  const full = minVanishFor({ baseFee: GWEI, gasUsed: 30_000_000n, gasLimit: 30_000_000n });
  assert.equal(full, minVanishFor({ baseFee: GWEI + GWEI / 8n, ...HALF_FULL }));
  assert.ok(full > 131749075771345088n);

  const { node, make, ops, done } = await setUp();
  try {
    const flow = make();
    // At the stand-in's own base fee, then at another one, with the next
    // block both inside a window and at a window's first block.
    for (const [baseFee, tip] of [
      [GWEI, 5],
      [3n * GWEI, 11],
      [3n * GWEI, 13],
    ]) {
      node.setBaseFee(baseFee);
      node.mineTo(tip);
      const before = node.requests.length;
      const min = await flow.minVanish();
      assert.equal(min, 4n * node.fee(node.tip() + 1), `base fee ${baseFee}, tip ${tip}`);
      // One header read, the tip's, and nothing else of the chain.
      const asked = node.requests.slice(before).map((r) => r.method);
      assert.deepEqual(asked, ["eth_getBlockByNumber"]);
      assert.equal(node.requests.at(-1).params[0], "latest");
    }
    assert.deepEqual(ops, [], "no worker request: no header chain is checked");
    assert.equal(flow.state.vanish, null);
  } finally {
    await done();
  }
});

// --- The page: app.mjs over the real flow ---

const tags = new Map([...html.matchAll(/<[a-z]+\b[^>]*\bid="([^"]+)"[^>]*>/gi)].map((m) => [m[1], m[0]]));

const Element = elementClass();

function startPage(make) {
  return startVanishPage(source, tags, Element, make);
}

test("a Vanish below the minimum is refused with one plain line", async () => {
  const prover = nodeProver();
  const { node, make, done } = await setUp({ prover });
  try {
    const page = startPage(make);
    await page.flow.walletConnect(testConnector());
    const min = 4n * node.fee(node.tip() + 1);
    // 0.1317... GHOST, shown rounded up to 4 decimals.
    assert.equal(min, 131749075771345088n);
    const LINE = "Vanish at least 0.1318 SPECTER: a smaller coin could not pay the Summon fee later.";

    const submit = async (amount) => {
      page.$("vanish-error").textContent = "";
      page.$("vanish-amount").value = amount;
      page.$("vanish-form").fire("submit");
      await until(`the answer to ${amount}`, () => page.$("vanish-error").textContent !== "" || page.visible().join() === "key");
    };

    for (const amount of ["0.1", formatGhost(min - 1n), "0.000000000000000001"]) {
      await submit(amount);
      assert.equal(page.$("vanish-error").textContent, LINE, amount);
      assert.deepEqual(page.visible(), ["form"], amount);
      assert.equal(page.flow.state.vanish, null, `no key is made for ${amount}`);
      assert.equal(page.$("error").textContent, "", "the flow's own text stays off the page");
    }
    assert.equal(node.accountTxs.length, 0, "no commit sent");
    assert.equal(node.requests.filter((r) => r.method === "eth_sendRawTransaction").length, 0);

    // The minimum itself goes on to the key screen.
    await submit(formatGhost(min));
    assert.equal(page.$("vanish-error").textContent, "");
    assert.deepEqual(page.visible(), ["key"]);
    assert.equal(page.flow.state.vanish.amount, min);
    assert.equal(node.accountTxs.length, 0, "nothing is sent before the check");
  } finally {
    await done();
  }
});

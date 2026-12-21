// A reveal under continued mining, a refusal on every attempt, and a
// final refusal. These slower cases run on a separate builder.

import assert from "node:assert/strict";
import test from "node:test";

import { HEAD_MOVED_SENDS } from "../src/flow.mjs";
import { PROOFS, RECIPIENT, isRevealSend, setUp } from "./support/flow-setup.mjs";
import { readyToReveal, sendsIn } from "./support/flow-reveal-setup.mjs";

// A node that keeps sealing a block every MINING_MS and refuses the first
// sends: its head never holds still, and the app's reveal is still taken
// while the node mines, without waiting for a still tip. (The page checks
// the seal of every header it adopts, about a quarter of a second each here,
// so the stand-in seals more slowly than that.)
const MINING_MS = 400;
test("a reveal refused while the node keeps mining goes through without its head holding still", async () => {
  let node = null;
  let takenWhileMining = null;
  const fetch = async (url, init) => {
    const call = JSON.parse(init.body);
    if (isRevealSend(call) && node.headMoving.refused === 0 && !node.headMoving.miner) {
      node.startMining(MINING_MS, { refuse: false });
      node.moveHeadOnReveal(2, { blocks: 1 });
    }
    const mining = node !== null && node.headMoving.miner !== null;
    const response = await globalThis.fetch(url, init);
    if (isRevealSend(call) && !(await response.clone().json()).error) takenWhileMining = mining;
    return response;
  };
  const set = await setUp({ fetch });
  ({ node } = set);
  const { flow, work, done } = set;
  try {
    await readyToReveal(node, flow);
    const fromWork = work.length;
    await flow.summonReveal({ amount: "0.25", recipient: RECIPIENT });
    assert.equal(node.headMoving.refused, 2, "refused while the node mined");
    assert.equal(takenWhileMining, true, "taken while the node still mined");
    const proofs = work.slice(fromWork).filter((w) => w.op === "prove");
    assert.ok(proofs.length >= 1 && proofs.length <= PROOFS);
    assert.ok(proofs.every((w) => !w.decoy && w.position === proofs[0].position), "each time of the same coin");
    assert.equal(node.reveals.length, 1);
  } finally {
    node.stopMining();
    await done();
  }
});

test("a reveal refused on every send of every proof while the head keeps moving surfaces the node's refusal", async () => {
  const { node, flow, work, done } = await setUp();
  try {
    await readyToReveal(node, flow);
    node.moveHeadOnReveal(1000, { blocks: 1 });
    const from = node.requests.length;
    const fromWork = work.length;
    await assert.rejects(flow.summonReveal({ amount: "0.25", recipient: RECIPIENT }), /kept moving/);
    const asked = node.requests.slice(from);
    const sends = sendsIn(asked);
    assert.equal(sends.length, HEAD_MOVED_SENDS * PROOFS, "at most 5 sends of each of the proofs");
    assert.equal(node.headMoving.refused, HEAD_MOVED_SENDS * PROOFS);
    assert.equal(asked.at(-1).method, "eth_sendRawTransaction", "nothing is asked after the last refusal");
    const proofs = work.slice(fromWork).filter((w) => w.op === "prove");
    assert.equal(proofs.length, PROOFS, "proved again after each proof's 5 refused sends, up to the bound");
    assert.ok(
      proofs.every((w) => !w.decoy && w.position === proofs[0].position && w.number === proofs[0].number),
      "each time of the same coin",
    );
    for (let p = 0; p < PROOFS; p += 1) {
      const own = sends.slice(p * HEAD_MOVED_SENDS, (p + 1) * HEAD_MOVED_SENDS).map((r) => r.params[0]);
      assert.equal(new Set(own).size, 1, `proof ${p + 1}'s envelope, 5 times`);
      if (p > 0) assert.notEqual(own[0], sends[(p - 1) * HEAD_MOVED_SENDS].params[0], `proof ${p + 1} is a new envelope`);
    }
    assert.equal(node.reveals.length, 0);
    assert.match(flow.state.error, /kept moving/);
  } finally {
    await done();
  }
});

test("any other refusal of a reveal is final", async () => {
  let refusals = 0;
  let askedBefore = null;
  let node = null;
  // An endpoint that refuses each reveal with another -32000 error.
  const fetch = async (url, init) => {
    if (isRevealSend(JSON.parse(init.body))) {
      refusals += 1;
      askedBefore = node.requests.length;
      const error = { code: -32000, message: "chain head moved" };
      return new Response(JSON.stringify({ jsonrpc: "2.0", id: 1, error }), { status: 200 });
    }
    return globalThis.fetch(url, init);
  };
  const set = await setUp({ fetch });
  ({ node } = set);
  const { flow, done } = set;
  try {
    await readyToReveal(node, flow);
    await assert.rejects(flow.summonReveal({ amount: "0.25", recipient: RECIPIENT }), (err) => err.message === "chain head moved");
    assert.equal(refusals, 1, "sent once");
    assert.equal(node.requests.length, askedBefore, "nothing is asked after the refusal");
    assert.equal(node.reveals.length, 0);
  } finally {
    await done();
  }
});

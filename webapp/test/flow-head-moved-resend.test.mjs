// The flow's reveal against a node whose head keeps moving, continued from
// flow-head-moved.test.mjs: a reveal the endpoint took before it refused,
// a new proof when the fee changes, and a retry on the same proof.

import assert from "node:assert/strict";
import test from "node:test";

import { RECIPIENT, SPEC_FEE, isRevealSend, setUp } from "./support/flow-setup.mjs";
import { readyToReveal, sendsIn, gethHeadMoved } from "./support/flow-reveal-setup.mjs";

// An endpoint that broadcasts the reveal, waits until its remainder can be
// revealed at another fee and only then answers with the head-moving
// refusal must not get a second payment: a new proof is only ever of the
// first proof's coin, and that coin is spent.
test("a reveal the endpoint took before it answered that the head moved is not paid again from the remainder", async () => {
  let node = null;
  const sends = [];
  const fetch = async (url, init) => {
    const call = JSON.parse(init.body);
    if (isRevealSend(call)) {
      sends.push(call.params[0]);
      const response = await globalThis.fetch(url, init);
      if (sends.length === 1) {
        assert.equal((await response.json()).error, undefined, "the node took the first send");
        const block = node.reveals[0].block;
        node.setBaseFee(2n * 10n ** 9n);
        node.mineTo(block + 40);
        node.foreignCommits(1);
        node.mineTo(block + 80);
        return new Response(gethHeadMoved(call.id), { status: 200, headers: { "content-type": "application/json" } });
      }
      return response;
    }
    return globalThis.fetch(url, init);
  };
  const set = await setUp({ fetch });
  ({ node } = set);
  const { flow, work, done } = set;
  try {
    await readyToReveal(node, flow);
    const fromWork = work.length;
    await assert.rejects(flow.summonReveal({ amount: "0.25", recipient: RECIPIENT }), /no longer unspent/);
    assert.equal(sends.length, 1, "nothing is sent again");
    assert.equal(node.reveals.length, 1, "one reveal is in a block");
    assert.equal(node.balances.get(RECIPIENT.toLowerCase()), 25n * 10n ** 16n, "the recipient is paid once");
    assert.deepEqual(
      work.slice(fromWork).filter((w) => w.op === "prove").map((w) => w.decoy),
      [false],
      "the first proof only: the remainder is never proved, and nothing stands in for it",
    );
    assert.match(flow.state.error, /no longer unspent/);
  } finally {
    await done();
  }
});

test("a reveal refused while the head moves is proved again once the fee changed", async () => {
  const { node, flow, work, done } = await setUp();
  try {
    await readyToReveal(node, flow);
    // The blocks that arrive during the node's check open a fee window at a
    // higher base fee: the proof's fee is no longer in force.
    node.setBaseFee(2n * 10n ** 9n);
    node.moveHeadOnReveal(1, { blocks: 4 });
    const from = node.requests.length;
    const fromWork = work.length;
    await flow.summonReveal({ amount: "0.25", recipient: RECIPIENT });
    const sends = sendsIn(node.requests.slice(from));
    assert.equal(sends.length, 2);
    assert.notEqual(sends[0].params[0], sends[1].params[0], "a new envelope");
    assert.deepEqual(work.slice(fromWork).filter((w) => w.op === "prove").map((w) => w.decoy), [false, false]);
    assert.equal(node.reveals.length, 1);
    assert.ok(node.reveals[0].fee > SPEC_FEE, "the reveal carries the raised fee");
  } finally {
    await done();
  }
});

// The CI node seals a block every 20 ms; the app sends one proof up to 5
// times, after one short wait and one look at the tip each time, so a fifth
// send the node takes lands.
test("a reveal the node refuses 4 times while its head moves is taken on its fifth send", async () => {
  const { node, flow, work, done } = await setUp();
  try {
    await readyToReveal(node, flow);
    node.moveHeadOnReveal(4, { blocks: 1 });
    const from = node.requests.length;
    const fromWork = work.length;
    await flow.summonReveal({ amount: "0.25", recipient: RECIPIENT });
    const asked = node.requests.slice(from);
    const sends = sendsIn(asked);
    assert.equal(node.headMoving.refused, 4);
    assert.equal(sends.length, 5, "four refused sends, then the one the node takes");
    assert.equal(new Set(sends.map((r) => r.params[0])).size, 1, "the same envelope each time");
    assert.equal(work.slice(fromWork).filter((w) => w.op === "prove").length, 1, "proved once");
    for (let i = 1; i < sends.length; i += 1) {
      const between = asked.slice(asked.indexOf(sends[i - 1]) + 1, asked.indexOf(sends[i]));
      assert.equal(between.filter((r) => r.method === "eth_blockNumber").length, 1, `one look at the tip before send ${i + 1}`);
    }
    assert.equal(node.reveals.length, 1);
    assert.equal(flow.state.error, null);
  } finally {
    await done();
  }
});

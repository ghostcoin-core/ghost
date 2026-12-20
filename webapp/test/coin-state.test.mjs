import assert from "node:assert/strict";
import test from "node:test";

import { toHex, word } from "../src/bytes.mjs";
import { DEFAULT_COMMIT_ENTRY, createFlow } from "../src/flow.mjs";
import { loadModule, nodeProver, openTestWallet } from "./support/env.mjs";
import { startFakeNode } from "./support/fake-node.mjs";
import { stateOf } from "./support/coin-state.mjs";

function answers(key, flow) {
  const words = key.split(" ");
  return flow.vanishSaved().map((p) => words[p - 1]);
}

async function setup(t, count, heightOffset = 0) {
  const ghost = await loadModule();
  const node = await startFakeNode({ ghost, commitEntry: DEFAULT_COMMIT_ENTRY, coinState: stateOf,
    heightOffset, genesisTime: 1_500_000_000 });
  t.after(() => node.close());
  // A pinned populated parent. Its leaves are needed only by the fixture.
  // Construct the full tree and the storage trie independently.
  for (let n = 0; n < count; n += 1) node.leaves.push({ commitment: word(n + 1) });
  node.mine();
  const worker = nodeProver();
  t.after(() => worker.terminate());
  const flow = createFlow({ prover: worker, endpoint: node.url, networks: node.networks({ pinAt: 1 }) });
  await openTestWallet(flow, node);
  const key = await flow.vanishStart("1");
  return { flow, node, key };
}

for (const count of [0, 100_000]) {
  test(`confirmed payment uses the same public state slots after ${count} leaves`, async (t) => {
    const { flow, node, key } = await setup(t, count);
    assert.ok((await flow.vanishCheck(answers(key, flow))).ok);
    assert.equal(flow.state.vanish.stage, "done");
    assert.equal(node.blocks.at(-1).leafCount, count + 1);
    const reads = node.requests.filter((r) => r.method === "eth_getProof");
    assert.equal(reads.length, 1);
    assert.deepEqual(reads[0].params[1], Array.from({ length: 36 }, (_, n) => toHex(word(n))));
    assert.deepEqual(reads[0].params[2], { blockHash: toHex(node.blocks[1].hash), requireCanonical: true });
    assert.equal(node.requests.filter((r) => r.method.startsWith("ghost_get")).length, 0);
    assert.deepEqual(node.requests.filter((r) => r.method === "eth_getBlockReceipts").map((r) => r.params[0]),
      [toHex(node.blocks[2].hash)]);
  });
}

test("invalid and incomplete state paths leave the payment pending until rechecked", async (t) => {
  const { flow, node, key } = await setup(t, 23);
  const parent = node.blocks[1];
  const good = parent.proof;
  parent.proof = structuredClone(good);
  parent.proof.storageProof[1].proof.pop();
  await assert.rejects(flow.vanishCheck(answers(key, flow)), /coin tree update/);
  assert.equal(flow.state.vanish.stage, "sent");
  for (const alter of [
    (p) => { p.accountProof[0] += "00"; },
    (p) => { p.storageProof[4].proof = p.storageProof[1].proof; },
    (p) => { p.storageProof[0].proof.push("0x80"); },
    (p) => { p.storageProof.pop(); },
    (p) => { p.storageProof.reverse(); },
    (p) => { p.storageProof[0].proof = Array(66).fill("0x01"); },
    (p) => { p.accountProof = ["0x" + "ff".repeat(533)]; },
    (p) => { p.address = "0x00"; },
  ]) {
    parent.proof = structuredClone(good);
    alter(parent.proof);
    await assert.rejects(flow.vanishRecheck(), /coin (state proof|tree update)/);
    assert.equal(flow.state.vanish.stage, "sent");
  }
  parent.proof = good;
  assert.equal((await flow.vanishRecheck()).stage, "done");
  assert.equal(node.accountTxs.length, 1);
  assert.equal(node.requests.filter((r) => r.method.startsWith("ghost_get")).length, 0);
});

test("five years of preceding blocks add no reads to a fresh balance and a reveal", async (t) => {
  const offset = 5 * 365 * 24 * 60 * 2;
  const { flow, node, key } = await setup(t, 0, offset);
  const { block } = await flow.vanishCheck(answers(key, flow));
  assert.equal(block, offset + 2);
  node.mineTo(block - offset + 10);
  const start = node.requests.length;
  const worker = nodeProver();
  t.after(() => worker.terminate());
  const fresh = createFlow({ prover: worker, endpoint: node.url, networks: node.networks({ pinAt: 1 }) });
  const balance = await fresh.summonOpen(key);
  assert.equal(balance.status, "unclaimed");
  assert.equal(balance.current.amount, 10n ** 18n);
  const reveal = await fresh.summonReveal({ amount: "0.25", recipient: "0x" + "22".repeat(20) });
  assert.equal(reveal.stage, "done");
  assert.equal(node.reveals.length, 1);
  assert.equal(fresh.state.summon.current.amount + reveal.out + reveal.fee, 10n ** 18n);
  const calls = node.requests.slice(start);
  const heights = calls.filter((r) => r.method === "eth_getBlockByNumber").map((r) => Number(BigInt(r.params[0])));
  assert.equal(Math.min(...heights), offset + 1);
  assert.ok(heights.length < 30);
  assert.equal(calls.some((r) => r.method.startsWith("ghost_get")), false);
  assert.ok(calls.some((r) => r.method === "eth_getBlockReceipts" && r.params[0] === toHex(node.blocks[block - offset].hash)));
  assert.ok(calls.some((r) => r.method === "eth_getProof" && r.params[2].blockHash === toHex(node.blocks.at(-2).hash)));
});

test("a missing receipt after a pristine checkpoint cannot become an empty balance", async (t) => {
  const { flow, node, key } = await setup(t, 0);
  await flow.vanishCheck(answers(key, flow));
  node.mineTo(13);
  node.dishonest.receipts = () => [];
  await assert.rejects(flow.summonOpen(key), /receipts root/);
  assert.equal(node.requests.some((r) => r.method.startsWith("ghost_get")), false);
});

test("a displaced payment cannot keep its success or invite a second payment from a missing hint", async (t) => {
  const { flow, node, key } = await setup(t, 0);
  assert.ok((await flow.vanishCheck(answers(key, flow))).ok);
  assert.equal(flow.state.vanish.stage, "done");
  node.reorg();
  assert.equal((await flow.vanishRecheck()).stage, "sent");
  assert.equal(node.accountTxs.length, 1);
  assert.equal(node.requests.filter((r) => r.method.startsWith("ghost_get")).length, 0);
});

test("a missing recent checkpoint stops before a historical sync or a new payment", async (t) => {
  const { flow, node, key } = await setup(t, 0);
  // A tip arbitrarily far ahead must not drive a height-sized allocation.
  const worker = nodeProver();
  t.after(() => worker.terminate());
  const fetch = async (url, init) => {
    const call = JSON.parse(init.body);
    if (call.method !== "eth_blockNumber") return globalThis.fetch(url, init);
    return Response.json({ id: call.id, jsonrpc: "2.0", result: "0x503340" });
  };
  const fresh = createFlow({ prover: worker, endpoint: node.url, networks: node.networks({ pinAt: 1 }), fetch });
  await openTestWallet(fresh, node);
  await assert.rejects(fresh.summonOpen(key), /checkpoint/);
  const own = await fresh.vanishStart("1");
  await assert.rejects(fresh.vanishCheck(answers(own, fresh)), /nothing was sent/);
  assert.equal(node.accountTxs.length, 0);
  assert.ok(node.requests.filter((r) => r.method === "eth_getBlockByNumber").length < 3);
  assert.equal(flow.state.vanish.stage, "shown");
});

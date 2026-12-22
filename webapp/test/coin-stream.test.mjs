// Check both passes of a production-depth history directly on the shipped
// module. No network outside the local fixture and no real accounts.
import assert from "node:assert/strict";
import test from "node:test";
import { toHex } from "../src/bytes.mjs";
import { DEFAULT_COMMIT_ENTRY, receiptBytes } from "../src/flow.mjs";
import { Ghost } from "../src/wasm.mjs";
import { readHeader } from "../src/header.mjs";
import { stateOf } from "./support/coin-state.mjs";
import { buildModuleIfMissing, loadModule, wasmPath } from "./support/env.mjs";
import { TEST_CHAIN_PARAMS, startFakeNode } from "./support/fake-node.mjs";
import { GHOST, RECIPIENT } from "./support/flow-setup.mjs";

buildModuleIfMissing(wasmPath);
const random = () => crypto.getRandomValues(new Uint8Array(32));

test("the wire count reaches a full tree without wrapping the last index", () => {
  const ghost = new Ghost();
  const read = (count) => {
    const encoded = new Uint8Array(16);
    const view = new DataView(encoded.buffer);
    view.setUint32(0, 1);
    view.setUint32(4, 3);
    view.setBigUint64(8, BigInt(count));
    ghost.call = (name) => {
      assert.equal(name, "ghost_verify_coins");
      return encoded;
    };
    return ghost.verifyCoins({ frames: [new Uint8Array()] }).places;
  };
  for (const count of [2 ** 32 - 1, 2 ** 32]) {
    assert.deepEqual(read(count), [{ treeIndex: 3, count }]);
  }
  assert.throws(() => read(2 ** 32 + 1), /too many coins/);
});

async function captured(t) {
  const ghost = await loadModule();
  const genesisTimestamp = 1_500_000_000;
  const node = await startFakeNode({ ghost, commitEntry: DEFAULT_COMMIT_ENTRY, coinState: stateOf, genesisTime: genesisTimestamp });
  t.after(() => node.close());
  const key = ghost.newKey(random());
  const chainId = node.chainId;
  const coin = ghost.commit({ key, amount: GHOST, chainId, seed: random() });
  node.mineTo(2);
  await node.wallet(RECIPIENT).request({
    method: "eth_sendTransaction",
    params: [{ from: RECIPIENT, to: DEFAULT_COMMIT_ENTRY, value: "0x" + GHOST.toString(16), data: toHex(coin.payload) }],
  });
  node.foreignCommits(1);
  node.mineTo(6);
  const raw = n => readHeader(node.blocks[n].json).rlp;
  const select = () => {
    const blockHash = ghost.chainStart({ params: TEST_CHAIN_PARAMS, start: {
      height: 6, header: raw(6), totalWork: 7, genesisTimestamp, keyBlocks: [[0, node.blocks[0].hash]],
    } });
    assert.equal(ghost.coinAncestor({ height: 6, blockHash, headers: [5, 4, 3, 2].map(raw) }).pristine, true);
  };
  select();
  const blocks = node.blocks.slice(2).map(block => ({
    header: readHeader(block.json).rlp, receipts: block.receipts.map(receiptBytes),
  }));
  const { frames } = ghost.coinFrames({ blocks });
  const first = frames.slice(0, 2);
  const next = frames.slice(2);
  const begin = () => ghost.beginCoins({ height: 2, blockHash: node.blocks[2].hash });
  const check = frames => ghost.verifyCoins({ frames }).places.map(p => p.count);
  const seal = () => {
    begin();
    assert.deepEqual(check(first), [0, 1]);
    assert.deepEqual(check(next), [2, 2, 2]);
    assert.equal(ghost.sealCoins().ok, true);
  };
  const read = (frames, id = chainId) => ghost.openCoins({ chainId: id, key, frames });
  return { ghost, first, next, read, begin, check, seal, select, coin, node, key, chainId, raw };
}

test("an earlier match gets its path only at the settled block of a later batch", async t => {
  const { ghost, first, next, read, seal, coin } = await captured(t);
  seal();
  const early = read(first);
  assert.equal(early.found.length, 1);
  assert.deepEqual(early.found[0].commitment, coin.commitment);
  assert.deepEqual(early.paths, []);
  const final = read(next);
  assert.deepEqual(final.found, []);
  assert.equal(final.paths.length, 1);
  assert.equal(final.paths[0].position, 0);
  assert.equal(final.paths[0].treeIndex, 0);
  assert.equal(final.paths[0].path.length, 1024);
  assert.equal(ghost.finishCoins().ok, true);
  assert.throws(() => ghost.finishCoins(), /no active/);
});

test("checked bytes, order, completion and chain selection bind the local replay", async t => {
  const { ghost, first, next, read, begin, check, seal, select } = await captured(t);
  begin();
  assert.throws(() => read(first), /not sealed/);
  begin();
  assert.throws(() => check(next), /continuous chain/);
  begin();
  check(first);
  assert.throws(() => ghost.sealCoins(), /selected tip/);
  for (const offset of [140 + 40, 140 + 421]) {
    const changed = first.map(frame => frame.slice());
    changed[1][offset] ^= 1;
    begin();
    assert.throws(() => check(changed), /checked receipts/);
    seal();
    assert.throws(() => read(changed), /changed after verification/);
    assert.throws(() => read(first), /no active/);
  }
  seal();
  assert.throws(() => read(next), /changed after verification/);
  seal();
  read(first);
  assert.throws(() => ghost.finishCoins(), /incomplete/);
  seal();
  read(first);
  assert.throws(() => read(next, 0n), /chain identifier/);
  seal();
  ghost.discardCoins();
  assert.throws(() => read(first), /no active/);
  seal();
  select();
  assert.throws(() => read(first), /no active/);
  begin();
  assert.throws(() => check(first), /checked receipts/);
});

test("only the latest unspent match gets a path after several batches and a quiet settled block", async t => {
  const ghost = await loadModule();
  const genesisTimestamp = 1_500_000_000;
  const node = await startFakeNode({ ghost, commitEntry: DEFAULT_COMMIT_ENTRY, coinState: stateOf, genesisTime: genesisTimestamp });
  t.after(() => node.close());
  const key = ghost.newKey(random());
  const chainId = node.chainId;
  node.mineTo(2);
  for (let i = 0; i < 6; i++) {
    const coin = ghost.commit({ key, amount: GHOST, chainId, seed: random() });
    await node.wallet(RECIPIENT).request({
      method: "eth_sendTransaction",
      params: [{ from: RECIPIENT, to: DEFAULT_COMMIT_ENTRY, value: "0x" + GHOST.toString(16), data: toHex(coin.payload) }],
    });
  }
  node.foreignCommits(1);
  node.mineTo(12);
  const raw = n => readHeader(node.blocks[n].json).rlp;
  const blockHash = ghost.chainStart({ params: TEST_CHAIN_PARAMS, start: {
    height: 12, header: raw(12), totalWork: 13, genesisTimestamp, keyBlocks: [[0, node.blocks[0].hash]],
  } });
  const headers = Array.from({ length: 10 }, (_, i) => raw(11 - i));
  assert.equal(ghost.coinAncestor({ height: 12, blockHash, headers }).pristine, true);
  const blocks = node.blocks.slice(2).map(block => ({
    header: readHeader(block.json).rlp, receipts: block.receipts.map(receiptBytes),
  }));
  const { frames } = ghost.coinFrames({ blocks });
  ghost.beginCoins({ height: 2, blockHash: node.blocks[2].hash });
  for (const frame of frames) ghost.verifyCoins({ frames: [frame] });
  ghost.sealCoins();
  const opened = frames.map(frame => ghost.openCoins({ chainId, key, frames: [frame] }));
  assert.equal(ghost.finishCoins().ok, true);
  assert.deepEqual(opened.flatMap(r => r.found.map(c => [c.position, c.spent])),
    Array.from({ length: 6 }, (_, i) => [i, false]));
  assert.equal(opened[8].found.length, 0);
  assert.deepEqual(opened.flatMap((r, i) => r.paths.map(p => [i + 2, p.treeIndex, p.position])), [[10, 0, 5]]);
});

test("resume consumes exactly one checked boundary of the selected chain", async t => {
  const { ghost, node, key, chainId, raw, select } = await captured(t);
  const start = () => {
    ghost.chainStart({ params: TEST_CHAIN_PARAMS, start: {
      height: 2, header: raw(2), totalWork: 3, genesisTimestamp: 1_500_000_000, keyBlocks: [[0, node.blocks[0].hash]],
    } });
    const headers = node.blocks.slice(3).map((b) => ({ hash: b.hash, rlp: readHeader(b.json).rlp }));
    assert.equal(ghost.chainAdd({ now: 1_500_000_600, headers }).adopted, 4);
    return ghost.coinFrames({ blocks: node.blocks.slice(2).map(b => ({
      header: readHeader(b.json).rlp, receipts: b.receipts.map(receiptBytes),
    })) }).frames;
  };
  const frames = start();
  const anchor = {
    chainId, oldTip: 6, oldHash: node.blocks[6].hash, height: 4,
    blockHash: node.blocks[4].hash, treeIndex: 0, count: 2,
  };
  const read = () => {
    ghost.beginCoins({ height: 2, blockHash: node.blocks[2].hash });
    ghost.verifyCoins({ frames });
    ghost.sealCoins();
    const { found, paths } = ghost.openCoins({ chainId, key, frames });
    assert.equal(ghost.finishCoins().ok, true);
    return { position: found[0].position, commitment: found[0].commitment, path: paths[0].path };
  };
  assert.equal(ghost.resumeCoins(anchor).resumed, false);
  for (const change of [
    { oldTip: 5 }, { oldHash: node.blocks[5].hash }, { height: 5 }, { blockHash: node.blocks[3].hash },
    { treeIndex: 1 }, { chainId: 0n }, { count: 1 }, { count: 2 ** 32 },
  ]) {
    read();
    assert.equal(ghost.resumeCoins({ ...anchor, ...change }).resumed, false);
    assert.equal(ghost.resumeCoins(anchor).resumed, false);
    assert.throws(() => ghost.verifyCoins({ frames }), /no active/);
  }
  const suffix = frames.slice(-2);
  read();
  assert.equal(ghost.resumeCoins(anchor).resumed, true);
  assert.throws(() => ghost.verifyCoins({ frames: suffix.slice(1) }), /continuous chain/);
  read();
  assert.equal(ghost.resumeCoins(anchor).resumed, true);
  ghost.verifyCoins({ frames: suffix.slice(0, 1) });
  assert.throws(() => ghost.sealCoins(), /selected tip/);
  for (const field of ["commitment", "path", null]) {
    const prior = read();
    assert.equal(ghost.resumeCoins(anchor).resumed, true);
    ghost.verifyCoins({ frames: suffix });
    ghost.sealCoins();
    const open = () => ghost.openCoins({ chainId, key, frames: suffix, prior });
    if (field) {
      prior[field][0] ^= 1;
      assert.throws(open, /path does not match/);
      assert.throws(() => ghost.finishCoins(), /no active/);
    } else {
      assert.deepEqual(open(), { found: [], paths: [] });
      assert.equal(ghost.finishCoins().ok, true);
    }
  }
  select();
  assert.equal(ghost.resumeCoins(anchor).resumed, false);
});

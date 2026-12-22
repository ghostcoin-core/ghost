// A populated checkpoint. All three public views are the local stand-in.
// No request may depend on the key, including when a record is malformed.
import assert from "node:assert/strict";
import test from "node:test";

import { toHex, word } from "../src/bytes.mjs";
import { DEFAULT_COMMIT_ENTRY, createFlow, receiptBytes } from "../src/flow.mjs";
import { readHeader } from "../src/header.mjs";
import { HEADER_BATCH, PUBLIC_ENDPOINTS } from "../src/rpc.mjs";
import { markerRoot, stateOf } from "./support/coin-state.mjs";
import { buildModuleIfMissing, loadModule, nodeProver, wasmPath } from "./support/env.mjs";
import { TEST_CHAIN_PARAMS, startFakeNode } from "./support/fake-node.mjs";
import { GHOST, RECIPIENT, answersFor } from "./support/flow-setup.mjs";

buildModuleIfMissing(wasmPath);
const ghost = await loadModule();
const GENESIS = 1_500_000_000;
const GAP = 5 * 365 * 24 * 60 * 2;
const freshKey = () => ghost.newKey(crypto.getRandomValues(new Uint8Array(32)));
const triedNote = (ops) => ops.includes("restore") || ops.includes("openCoins");

async function fixture(t, { gap = 0, treeLeaves } = {}) {
  const node = await startFakeNode({ ghost, commitEntry: DEFAULT_COMMIT_ENTRY, coinState: stateOf,
    heightOffset: gap, genesisTime: GENESIS, treeLeaves });
  t.after(() => node.close());
  const make = (key, amount = GHOST) => ({
    ...ghost.commit({ key, amount, chainId: node.chainId, seed: crypto.getRandomValues(new Uint8Array(32)) }), amount,
  });
  const append = ({ payload, amount }) => node.wallet(RECIPIENT).request({
    method: "eth_sendTransaction",
    params: [{ from: RECIPIENT, to: DEFAULT_COMMIT_ENTRY, value: "0x" + amount.toString(16), data: toHex(payload) }],
  });
  function page(pinAt, hooks = {}) {
    const worker = nodeProver();
    t.after(() => worker.terminate());
    const ops = [];
    const reads = [];
    const flow = createFlow({
      prover: {
        async request(op, args, progress) {
          ops.push(op);
          hooks.worker?.(op, args);
          const result = await worker.request(op, args, progress);
          hooks.result?.(op, result);
          if (op === "prove") hooks.proved?.();
          return result;
        },
      },
      endpoint: PUBLIC_ENDPOINTS[0],
      networks: node.networks({ pinAt }),
      treeLeaves,
      clock: () => GENESIS + (gap + node.tip()) * 30,
      sleep: async () => {},
      fetch: async (url, init) => {
        assert.ok(PUBLIC_ENDPOINTS.includes(url));
        const calls = [JSON.parse(init.body)].flat();
        for (const { method, params } of calls) {
          reads.push([url, method, method === "eth_sendRawTransaction" ? [] : params]);
        }
        const response = await fetch(node.url, init);
        hooks.read?.(calls);
        return response;
      },
    });
    return { flow, ops, reads, close: () => worker.terminate() };
  }
  return { node, make, append, page };
}

test("the worker links every batch to the selected pin and checks all three roots", async (t) => {
  const { node } = await fixture(t);
  node.mineTo(4);
  node.foreignCommits(1);
  node.mineTo(8);
  assert.equal(markerRoot(ghost, []), node.blocks[0].json.coinMarkerRoot);
  const raw = (n) => readHeader(node.blocks[n].json).rlp;
  const begin = (height = 8, header = raw(height)) => ghost.chainStart({ params: TEST_CHAIN_PARAMS, start: {
    height, header, totalWork: height + 1, genesisTimestamp: GENESIS, keyBlocks: [[0, node.blocks[0].hash]],
  } });
  const check = (height, ...numbers) => ghost.coinAncestor({
    height, blockHash: node.blocks[height].hash, headers: numbers.map(raw),
  });
  begin();
  assert.throws(() => check(8));
  assert.throws(() => check(8, ...Array(HEADER_BATCH + 1).fill(7)), /too many/);
  assert.throws(() => check(7, 6));
  assert.throws(() => check(8, 7, 5));
  assert.throws(() => check(8, 7, 7));
  assert.equal(check(8, 7, 6).pristine, false);
  assert.throws(() => check(7, 6, 5));
  assert.deepEqual(check(6, 5, 4), { pristine: true, height: 4n, hash: node.blocks[4].hash });
  assert.throws(() => check(4, 3), /selected branch/);
  check(8, 7, 6);
  begin();
  assert.throws(() => check(6, 5, 4), /selected branch/);
  for (const field of ["coinTreeRoot", "coinLookupRoot", "coinMarkerRoot"]) {
    const parent = readHeader({ ...node.blocks[4].json, [field]: toHex(word(1)) }).rlp;
    const child = readHeader({ ...node.blocks[5].json, parentHash: toHex(ghost.keccak256(parent)) }).rlp;
    const blockHash = begin(5, child);
    assert.equal(ghost.coinAncestor({ height: 5, blockHash, headers: [parent] }).pristine, false);
    assert.throws(() => ghost.coinAncestor({ height: 6, blockHash, headers: [parent] }));
    assert.throws(() => ghost.coinAncestor({ height: 5, blockHash, headers: [raw(4)] }));
  }
});

test("the worker requires exactly the verified empty ancestor through the selected tip", async (t) => {
  const { node } = await fixture(t);
  node.mineTo(2);
  node.foreignCommits(1);
  node.mineTo(5);
  const raw = (n) => readHeader(node.blocks[n].json).rlp;
  const begin = () => ghost.chainStart({ params: TEST_CHAIN_PARAMS, start: {
    height: 5, header: raw(5), totalWork: 6, genesisTimestamp: GENESIS, keyBlocks: [[0, node.blocks[0].hash]],
  } });
  const add = () => ghost.receiptsAdd(node.blocks.map((block) => ({
    header: readHeader(block.json).rlp, receipts: block.receipts.map(receiptBytes),
  })));
  const check = (...numbers) => ghost.checkCoinSpends(numbers.map((n) => node.blocks[n].hash));
  const blockHash = begin();
  add();
  assert.throws(() => check(2, 3, 4, 5), /checked empty start/);
  assert.equal(ghost.coinAncestor({ height: 5, blockHash, headers: [raw(4), raw(3), raw(2)] }).pristine, true);
  check(2, 3, 4, 5);
  assert.throws(() => check(), /missing coin history/);
  assert.throws(() => check(1, 2, 3, 4, 5), /checked empty start/);
  assert.throws(() => check(3, 4, 5), /checked empty start/);
  assert.throws(() => check(2, 3, 4), /selected chain/);
  assert.throws(() => check(2, 4, 5), /continuous chain/);
  assert.throws(() => check(2, 4, 3, 5), /continuous chain/);
  assert.throws(() => check(2, 3, 3, 4, 5), /continuous chain/);
  begin();
  assert.throws(() => check(2, 3, 4, 5), /missing initial coin receipts/);
  add();
  assert.throws(() => check(2, 3, 4, 5), /checked empty start/);
});

test("an older funded key and a missing key request identical public ranges without genesis or tree pages", async (t) => {
  const { node, make, append, page } = await fixture(t, { gap: GAP });
  node.mineTo(2);
  const key = freshKey();
  const real = make(key);
  const decoy = make(freshKey());
  decoy.payload.set(real.payload.slice(-16), decoy.payload.length - 16);
  await append(decoy); // a copied lookup tag cannot decide which note belongs to the key
  await append(real);
  node.foreignCommitsInOneBlock(62);
  const pin = HEADER_BATCH + 12;
  node.mineTo(pin + 5);
  const a = page(pin);
  const balance = await a.flow.summonOpen(key);
  assert.equal(balance.status, "unclaimed");
  assert.equal(balance.current.amount, GHOST);
  assert.equal(balance.current.position, 1);
  assert.equal(balance.coins.length, 1);
  assert.ok(a.ops.filter((op) => op === "coinAncestor").length > 1);
  assert.equal(balance.amountMatches, 64);
  assert.deepEqual(a.ops.filter((op) => ["beginCoins", "verifyCoins", "sealCoins", "openCoins", "finishCoins"].includes(op)),
    ["beginCoins", "verifyCoins", "verifyCoins", "sealCoins", "openCoins", "openCoins", "finishCoins"]);
  assert.ok(a.ops.includes("coinFrames") && a.ops.lastIndexOf("coinFrames") < a.ops.indexOf("beginCoins"));
  assert.ok(!a.ops.some((op) => ["receiptsAdd", "receiptsCheck", "checkCoinSpends", "restore"].includes(op)));
  const cold = a.reads.slice();
  const heights = cold.filter(([, method, [n]]) => method === "eth_getBlockByNumber" && n !== "latest")
    .map(([, , [n]]) => Number(BigInt(n)));
  assert.ok(Math.min(...heights) >= GAP - HEADER_BATCH);
  assert.ok(heights.length < pin + HEADER_BATCH + 12);
  assert.ok(cold.every(([, method]) => ["eth_chainId", "eth_blockNumber", "eth_getBlockByNumber", "eth_getBlockReceipts"].includes(method)));
  const receipts = (reads) => reads.filter(([, m]) => m === "eth_getBlockReceipts").map(([, , [id]]) => id);
  assert.deepEqual(receipts(cold), node.blocks.slice(3, 6).map((b) => toHex(b.hash)));
  const b = page(pin);
  assert.equal((await b.flow.summonOpen(freshKey())).status, "not-found");
  assert.deepEqual(b.reads, cold);
  b.close();
  assert.equal((await a.flow.summonRefresh()).status, "unclaimed");
  assert.deepEqual(receipts(a.reads.slice(cold.length)), []);
  node.foreignCommits(1);
  assert.equal((await a.flow.summonRefresh()).current.amount, GHOST);
  assert.deepEqual(receipts(a.reads.slice(cold.length)), [toHex(node.blocks.at(-1).hash)]);
  assert.ok(a.reads.every(([, method]) => !method.startsWith("ghost_")));
});

test("recovery checks every batch in order, replays immutable frames and discards an interrupted opening", async (t) => {
  const { node, make, append, page } = await fixture(t);
  const key = freshKey();
  node.mineTo(2);
  await append(make(key));
  node.mineTo(HEADER_BATCH + 4);
  node.foreignCommits(1);
  const pin = 2 * HEADER_BATCH + 6;
  node.mineTo(pin - 2);
  node.foreignCommits(1);
  node.mineTo(pin + 5);
  const verified = [];
  const opened = [];
  let breakAt = "verifyCoins";
  const { flow, reads, ops } = page(pin, {
    worker(op, args) {
      if (op === "coinFrames") assert.ok(args.blocks.length <= HEADER_BATCH);
      if (op === "finishCoins" && breakAt === op) throw new Error("interrupted finish");
      if (op !== "verifyCoins" && op !== "openCoins") return;
      assert.ok(args.frames.length > 0 && args.frames.length <= HEADER_BATCH);
      const heights = args.frames.map((f) => Number(new DataView(f.buffer, f.byteOffset).getBigUint64(0)));
      if (op === "verifyCoins") {
        assert.ok(!("key" in args));
        verified.push(heights);
      } else {
        assert.ok(args.key === key && args.chainId === node.chainId);
        opened.push(heights);
      }
      if (breakAt === op && heights[0] === 2 + HEADER_BATCH) args.frames.reverse();
    },
    result(op, result) {
      if (op === "openCoins" && breakAt === "birth" && result.found.length) result.found[0].salt[0] ^= 1;
    },
  });
  const refused = () => {
    assert.equal(flow.state.summon.status, "refused");
    assert.equal(flow.state.summon.current, null);
    assert.ok(!ops.includes("prove"));
  };
  await assert.rejects(flow.summonOpen(key), /continuous chain/);
  refused();
  assert.ok(!triedNote(ops));
  const afterColdRead = reads.length;
  for (const [fault, why] of [["openCoins", /changed after verification/], ["birth", /differs from its receipt/],
    ["finishCoins", /interrupted finish/]]) {
    breakAt = fault;
    await assert.rejects(flow.summonRefresh(), why);
    refused();
    assert.equal(ops.at(-1), "discardCoins");
  }
  breakAt = null;
  verified.length = opened.length = 0;
  const balance = await flow.summonRefresh();
  assert.deepEqual(verified.map((part) => part.length), [HEADER_BATCH, HEADER_BATCH, 10]);
  assert.deepEqual(verified.flat(), Array.from({ length: node.tip() - 1 }, (_, i) => i + 2));
  assert.deepEqual(opened, verified);
  assert.equal(balance.current.position, 0);
  assert.equal(balance.amountMatches, 3);
  assert.deepEqual(balance.cover, { height: node.tip() - 2, covers: 3, total: 3 });
  assert.ok(!reads.slice(afterColdRead).some(([, method]) => method === "eth_getBlockReceipts"));
  assert.ok(!reads.some(([, method]) => method.startsWith("ghost_") || method === "eth_sendRawTransaction"));
});

test("a worker frame for another block is not cached or sent to recovery", async (t) => {
  const { node, page, make, append } = await fixture(t);
  node.mineTo(2);
  const key = freshKey();
  await append(make(key));
  node.mineTo(13);
  let alter = true;
  const { flow, ops } = page(8, {
    result(op, result) {
      if (op === "coinFrames" && alter) result.frames[0][8] ^= 1;
    },
  });
  await assert.rejects(flow.summonOpen(key), /frame differs from block/);
  assert.equal(flow.state.summon.status, "refused");
  assert.ok(!triedNote(ops) && !ops.includes("beginCoins"));
  alter = false;
  assert.equal((await flow.summonRefresh()).current.amount, GHOST);
});

test("a recent coin waits for its exact settled path while later appends change only the total", async (t) => {
  const { node, page, make, append } = await fixture(t);
  const key = freshKey();
  node.mineTo(2);
  node.foreignCommits(1);
  node.mineTo(12);
  await append(make(key, 2n * GHOST));
  let drop = false;
  const { flow } = page(8, {
    result(op, result) {
      if (drop && op === "openCoins") result.paths = [];
    },
  });
  const waiting = await flow.summonOpen(key);
  assert.equal(waiting.amountMatches, 1);
  assert.equal(waiting.cover, null);
  assert.equal(waiting.wait.from, 15);
  node.foreignCommits(2);
  drop = true;
  await assert.rejects(flow.summonRefresh(), /path is missing/);
  assert.equal(flow.state.summon.status, "refused");
  assert.equal(flow.state.summon.current, null);
  drop = false;
  const settled = await flow.summonRefresh();
  assert.equal(settled.amountMatches, 1);
  assert.deepEqual(settled.cover, { height: 13, covers: 2, total: 4 });
});

test("a failure in an earlier batch cannot open a note or force a second download of checked receipts", async (t) => {
  const { node, make, append, page } = await fixture(t);
  node.mineTo(2);
  const key = freshKey();
  await append(make(key));
  node.mineTo(16);
  node.foreignCommits(1);
  node.mineTo(27);
  const { flow, reads, ops } = page(22);
  const receipts = () => reads.filter(([, m]) => m === "eth_getBlockReceipts").map(([, , [hash]]) => hash);
  const id = (n) => toHex(node.blocks[n].hash);
  node.dishonest.receipts = (n, list) => n === 3 ? [] : list;
  await assert.rejects(flow.summonOpen(key), /receipts root/);
  assert.deepEqual(receipts(), [id(17), id(3)]);
  assert.equal(flow.state.summon.status, "refused");
  assert.ok(!triedNote(ops));
  node.dishonest.receipts = null;
  assert.equal((await flow.summonRefresh()).current.amount, GHOST);
  assert.deepEqual(receipts(), [id(17), id(3), id(3)]);
});

test("a coin in the very first block still requires the checked genesis", async (t) => {
  const { node, make, append, page } = await fixture(t);
  const key = freshKey();
  await append(make(key));
  node.mineTo(13);
  const { flow, reads, ops } = page(8);
  node.dishonest.header = (h) => h.number === "0x0" ? null : h;
  await assert.rejects(flow.summonOpen(key), /no block 0/);
  assert.equal(flow.state.summon.status, "refused");
  assert.ok(!triedNote(ops));
  node.dishonest.header = null;
  assert.equal((await flow.summonRefresh()).current.amount, GHOST);
  assert.equal(reads.filter(([, m, [h]]) => m === "eth_getBlockByNumber" && h === "0x0").length, 2);
  assert.ok(!reads.some(([, method]) => method.startsWith("ghost_")));
});

test("missing parents, wrong links and altered receipt notes or salts refuse before opening any note", async (t) => {
  const { node, make, append, page } = await fixture(t);
  node.mineTo(2);
  const key = freshKey();
  await append(make(key));
  node.mineTo(17);
  const { flow, reads, ops } = page(12);
  const refused = async (why) => {
    await assert.rejects(flow.summonOpen(key), why);
    assert.equal(flow.state.summon.status, "refused");
    assert.equal(flow.state.summon.current, null);
    assert.ok(!triedNote(ops) && !ops.includes("prove"));
    assert.ok(!reads.some(([, method]) => method === "eth_sendRawTransaction" || method.startsWith("ghost_")));
  };
  for (const [change, reason] of [
    [() => null, /no block/],
    [(h) => ({ ...h, hash: toHex(word(7)) }), /checked parent/],
    [(h) => ({ ...h, extraData: "0x07" }), /selected branch/],
  ]) {
    node.dishonest.header = (h) => h.number === "0x3" ? change(h) : h;
    await refused(reason);
  }
  node.dishonest.header = null;
  for (const byte of [72, 451, 452, 467]) {
    node.dishonest.receipts = (number, list) => {
      if (number === 3) {
        const log = list[0].logs[0];
        const at = 2 + 2 * byte;
        log.data = log.data.slice(0, at) + (log.data[at] === "0" ? "1" : "0") + log.data.slice(at + 1);
      }
      return list;
    };
    await refused(/receipts root/);
  }
  node.dishonest.receipts = () => [];
  await refused(/receipts root/);
  node.dishonest.receipts = null;
  assert.equal((await flow.summonOpen(key)).current.amount, GHOST);
  node.dishonest.header = (h) => h.number === "0x11" ? null : h;
  await assert.rejects(flow.summonRefresh(), /no block/);
  assert.equal(flow.state.summon.status, "refused");
  assert.equal(flow.state.summon.current, null);
  node.dishonest.header = null;
  assert.equal((await flow.summonRefresh()).current.amount, GHOST);
});

test("a linked populated checkpoint with inconsistent spent-marker state is refused", async (t) => {
  const { node, page } = await fixture(t);
  node.mineTo(2);
  node.foreignCommits(1);
  node.mineTo(5);
  const pin = node.blocks.at(-1);
  pin.json.coinMarkerRoot = toHex(word(9));
  pin.hash = ghost.keccak256(readHeader(pin.json).rlp);
  node.mineTo(10);
  const { flow, ops } = page(5);
  await assert.rejects(flow.summonOpen(freshKey()), /spent markers differ from the header of block 5/);
  assert.equal(flow.state.summon.status, "refused");
  assert.ok(!triedNote(ops));
});

test("authenticated receipts reconstruct complete earlier trees in position order", async (t) => {
  const { node, make, append, page } = await fixture(t, { treeLeaves: 3 });
  node.mineTo(2);
  node.foreignCommits(4);
  const key = freshKey();
  await append(make(key));
  node.foreignCommits(3);
  node.mineTo(16);
  let alter = "note";
  const checked = [];
  const { flow, reads, ops } = page(11, {
    worker(op, args) {
      if (op !== "receiptsCheck") return;
      checked.push(args.treeIndex);
      if (args.treeIndex !== 1) return;
      if (alter === "note") args.records[32] ^= 1;
      if (alter === "salt") args.salts[1][0] ^= 1;
    },
  });
  await assert.rejects(flow.summonOpen(key), /note.*differs/);
  alter = "salt";
  await assert.rejects(flow.summonOpen(key), /salt.*differs/);
  assert.ok(!triedNote(ops));
  alter = null;
  checked.length = 0;
  const balance = await flow.summonOpen(key);
  assert.deepEqual(checked, [0, 1, 2]);
  assert.deepEqual([balance.current.treeIndex, balance.current.position, balance.current.amount], [1, 1, GHOST]);
  assert.deepEqual(balance.cover, { height: 8, covers: 3, total: 3 });
  assert.ok(!reads.some(([, method]) => method.startsWith("ghost_")));
});

test("a new append during recovery must be checked before opening the key", async (t) => {
  const { node, page, make, append } = await fixture(t);
  const key = freshKey();
  node.mineTo(2);
  await append(make(key));
  node.mineTo(13);
  const { flow, ops } = page(8, {
    read(calls) {
      if (node.tip() === 13 && calls[0].method === "eth_getBlockReceipts") node.foreignCommits(1);
    },
  });
  node.dishonest.receipts = (n, list) => n === 14 ? [] : list;
  await assert.rejects(flow.summonOpen(key), /receipts root/);
  assert.equal(flow.state.summon.status, "refused");
  assert.ok(!triedNote(ops));
  node.dishonest.receipts = null;
  assert.equal((await flow.summonRefresh()).current.amount, GHOST);
});

test("a heavier fork during proof generation prevents sending the stale proof", async (t) => {
  const { node, page, make, append } = await fixture(t);
  const key = freshKey();
  node.mineTo(2);
  await append(make(key));
  node.mineTo(13);
  const { flow, reads } = page(8, {
    worker(op, args) {
      if (op !== "prove") return;
      assert.equal(args.path.length, 32 * 32);
      assert.ok(!("leaves" in args));
    },
    proved: () => node.reorg(),
  });
  await flow.summonOpen(key);
  await assert.rejects(flow.summonReveal({ amount: "0.25", recipient: RECIPIENT }), /replaced/);
  assert.equal(flow.state.summon.status, "refused");
  assert.equal(flow.state.summon.current, null);
  assert.ok(!reads.some(([, method]) => method === "eth_sendRawTransaction"));
  assert.equal((await flow.summonRefresh()).current.amount, GHOST);
});

test("an older key survives a retry, a partial reveal, a new funded pin, a claim and its reversal", async (t) => {
  const { node, page, make, append } = await fixture(t, { gap: GAP });
  const key = freshKey();
  node.mineTo(2);
  await append(make(key));
  node.mineTo(13);
  let sends = 0;
  const a = page(8, {
    read(calls) {
      if (calls[0].method === "eth_sendRawTransaction" && ++sends === 1) node.foreignCommits(1);
    },
  });
  assert.equal((await a.flow.summonOpen(key)).current.amount, GHOST);
  node.moveHeadOnReveal(1);
  const reveal = await a.flow.summonReveal({ amount: "0.25", recipient: RECIPIENT });
  assert.equal(reveal.stage, "done");
  assert.equal(sends, 2);
  assert.equal(node.reveals.length, 1);
  const attempts = a.reads.map(([, method]) => method);
  assert.ok(attempts.slice(attempts.indexOf("eth_sendRawTransaction"), attempts.lastIndexOf("eth_sendRawTransaction"))
    .includes("eth_getBlockReceipts"));
  a.close();

  const pin = node.tip() + 2;
  node.mineTo(pin + 5);
  const b = page(pin);
  const opened = await b.flow.summonOpen(key);
  assert.deepEqual(opened.coins.map((c) => [c.number, c.spent]), [[0n, true], [1n, false]]);
  const remainder = GHOST - reveal.out - reveal.fee;
  assert.equal(opened.current.amount, remainder);
  // A second open page sees only the receipts. It must retire the
  // previously live marker without the sending page's transaction data.
  const watcher = page(pin);
  assert.equal((await watcher.flow.summonOpen(key)).current.amount, remainder);
  watcher.ops.length = watcher.reads.length = 0;
  const next = await b.flow.claimStart();
  assert.ok((await b.flow.claimCheck(answersFor(next, b.flow.claimSaved()))).ok);
  assert.equal(b.flow.state.summon.status, "claimed");
  assert.equal(node.spent.length, 2);
  const spent = await watcher.flow.summonRefresh();
  assert.equal(spent.status, "claimed");
  assert.equal(spent.current, null);
  assert.ok(watcher.ops.includes("resumeCoins") && watcher.ops.includes("beginCoins"));
  assert.ok(!watcher.reads.some(([, method]) => method.startsWith("ghost_") || method === "eth_sendRawTransaction"));
  node.reorg();
  assert.equal((await watcher.flow.summonRefresh()).current.amount, remainder);
  assert.equal((await b.flow.summonRefresh()).current.amount, remainder);
  assert.equal(node.spent.length, 1);
  assert.ok([...a.reads, ...b.reads].every(([, method]) => !method.startsWith("ghost_")));
});

// A fresh page is the reference even when the old tip was two blocks
// ahead of the saved root. Both readings must include those blocks once.
test("refresh checks only the suffix, with identical public reads for present and missing keys", async (t) => {
  const { node, page, append, make } = await fixture(t);
  const key = freshKey();
  node.mineTo(2);
  await append(make(key));
  node.mineTo(12);
  node.foreignCommits(2);
  const checked = [];
  const opened = [];
  const resumes = [];
  const a = page(8, {
    worker(op, args) {
      if (op === "resumeCoins") {
        assert.deepEqual(Object.keys(args).sort(), ["blockHash", "chainId", "count", "height", "oldHash", "oldTip", "treeIndex"]);
        resumes.push(args);
      }
      if (op === "verifyCoins" || op === "openCoins") {
        const into = op === "verifyCoins" ? checked : opened;
        if (op === "verifyCoins") assert.deepEqual(Object.keys(args), ["frames"]);
        for (const row of args.frames) into.push(Number(new DataView(row.buffer, row.byteOffset).getBigUint64(0)));
      }
    },
  });
  const b = page(8);
  assert.equal((await a.flow.summonOpen(key)).amountMatches, 3);
  assert.equal((await b.flow.summonOpen(freshKey())).status, "not-found");
  const view = ({ status, current, coins, amountMatches, cover, wait, available, tip }) =>
    ({ status, current, coins, amountMatches, cover, wait, available, tip });
  for (const add of [0, 1, 2, 0]) {
    const old = node.tip();
    checked.length = opened.length = a.ops.length = b.ops.length = a.reads.length = b.reads.length = 0;
    node.foreignCommits(add);
    const actual = await a.flow.summonRefresh();
    assert.equal((await b.flow.summonRefresh()).status, "not-found");
    assert.deepEqual(a.reads, b.reads);
    assert.equal(a.reads.filter(([, m]) => m === "eth_getBlockReceipts").length, add);
    assert.ok(a.ops.includes("resumeCoins") && b.ops.includes("resumeCoins"));
    assert.ok(!a.ops.includes("beginCoins") && !b.ops.includes("beginCoins"));
    assert.equal(resumes.at(-1).oldTip, old);
    assert.equal(resumes.at(-1).height, old - 2);
    assert.deepEqual(checked, Array.from({ length: 2 + add }, (_, n) => old - 1 + n));
    assert.deepEqual(opened, checked);
    assert.equal(actual.amountMatches, node.tip() - 11);
    assert.deepEqual(actual.cover, { height: node.tip() - 2, covers: node.tip() - 13, total: node.tip() - 11 });
    const cold = page(8);
    assert.deepEqual(view(actual), view(await cold.flow.summonOpen(key)));
    cold.close();
  }
  // A different note for the same owner needs a different amount count.
  await append(make(key, 2n * GHOST));
  node.mineTo(node.tip() + 2);
  a.ops.length = b.ops.length = a.reads.length = b.reads.length = 0;
  const changed = await a.flow.summonRefresh();
  await b.flow.summonRefresh();
  assert.equal(changed.current.amount, 2n * GHOST);
  assert.equal(changed.amountMatches, 1);
  assert.equal(changed.coins.length, 2);
  assert.ok(a.ops.includes("resumeCoins") && a.ops.includes("beginCoins"));
  assert.deepEqual(a.reads, b.reads, "local fallback must not reveal a match");
  assert.equal(a.reads.filter(([, m]) => m === "eth_getBlockReceipts").length, 1);
  const after = await a.flow.summonRefresh();
  assert.deepEqual(view(after), view(changed));
});

test("a changed branch, key, endpoint or worker cannot carry over a prior opening", async (t) => {
  const { node, page, append, make } = await fixture(t);
  node.mineTo(2);
  node.foreignCommits(1);
  node.mineTo(9);
  const key = freshKey();
  await append(make(key));
  node.mineTo(13);
  let fault = null;
  const { flow, ops, reads } = page(7, {
    worker(op, args) {
      if (op === "resumeCoins" && fault === "count") args.count += 1;
      if (op === "openCoins" && fault === "path") args.prior.path[0] ^= 1;
      if (op === "openCoins" && fault === "interrupt") throw new Error("interrupted suffix");
    },
  });
  await flow.summonOpen(key);
  for (const [kind, reason] of [["path", /path does not match/], ["interrupt", /interrupted suffix/]]) {
    fault = kind;
    ops.length = 0;
    await assert.rejects(flow.summonRefresh(), reason);
    assert.equal(flow.state.summon.status, "refused");
    assert.equal(flow.state.summon.current, null);
    assert.ok(ops.includes("resumeCoins") && ops.includes("discardCoins"));
    fault = null;
    ops.length = 0;
    assert.equal((await flow.summonRefresh()).current.amount, GHOST);
    assert.ok(ops.includes("beginCoins") && !ops.includes("resumeCoins"));
  }
  fault = "count";
  ops.length = 0;
  assert.equal((await flow.summonRefresh()).current.amount, GHOST);
  assert.ok(ops.includes("resumeCoins") && ops.includes("beginCoins"));
  fault = null;
  const full = async (action, status) => {
    ops.length = 0;
    assert.equal((await action()).status, status);
    assert.ok(ops.includes("beginCoins") && !ops.includes("resumeCoins"));
  };
  flow.setEndpoint(PUBLIC_ENDPOINTS[1]);
  await full(() => flow.summonRefresh(), "unclaimed");
  await full(() => flow.summonOpen(freshKey()), "not-found");
  flow.summonClose();
  await full(() => flow.summonOpen(key), "unclaimed");
  node.reorg(1);
  await full(() => flow.summonRefresh(), "unclaimed");
  node.reorg(5);
  await full(() => flow.summonRefresh(), "not-found");
  assert.equal(flow.state.summon.current, null);
  assert.ok(!reads.some(([, m]) => m.startsWith("ghost_") || m === "eth_sendRawTransaction"));
});

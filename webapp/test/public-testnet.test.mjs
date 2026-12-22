// The public test network: this
// build's entry for it (header.mjs, NETWORKS) and its real chain.
//
// The entry's params are the network's own in ghost-node at v0.2.0 (3eee2bb08902)
// (params/ghost/testnet.go, TestNetParams: the 30-second launch preset of
// consensus/ghostrules with its own start and minimum difficulty), and its
// genesis is TestNetGenesis there, whose header carries the four lookup
// fields of decision 0004. The fixture holds blocks 0 to 24 of that chain as
// eth_getBlockByNumber (full transactions off) returned them, recorded from
// the v0.2.0 public test network: 23-item headers with real RandomX seals at
// the network's constants.
//
// The recorded headers are fed through the module's header chain at the
// entry's params from genesis. A second check uses the page with a trusted
// first block and a separate view for each endpoint.

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";

import { fromHex, toHex } from "../src/bytes.mjs";
import { POW_FAILED, checkTipWork, coherentHeads, createFlow } from "../src/flow.mjs";
import { NETWORKS, networkOf, readHeader } from "../src/header.mjs";
import { PUBLIC_ENDPOINTS } from "../src/rpc.mjs";
import { requireFreshPublisher, requiredDifficulty } from "../scripts/make-pin.mjs";
import { buildModuleIfMissing, loadModule, nodeProver, wasmPath } from "./support/env.mjs";

// The module is built as webapp/README.md's "Test it" builds it, when no
// build is there yet, with the toolchain CI pins.
buildModuleIfMissing(wasmPath);

const CHAIN_ID = 6_777_972;
const GENESIS_HASH = "0x7c89bbc7eaa62e1924c31cad47fa0d00228bd1c88af64a720ce7882e2783605f";
const GENESIS_TIMESTAMP = 1_797_256_800;
// ghost-node at v0.2.0 (3eee2bb08902): ghostrules.Launch30s() for the block time,
// half-life and drift; TestNetStartDifficulty (2^14) and TestNetMinDifficulty
// (2^12).
const GHOST_NODE_PARAMS = { blockTime: 30, halfLife: 3600, startDifficulty: 16384, minDifficulty: 4096, futureDrift: 30 };

const BLOCKS = JSON.parse(readFileSync(new URL("./fixtures/public-testnet-headers.json", import.meta.url), "utf8"));
const TIP = BLOCKS.length - 1;
const PIN = {
  hash: BLOCKS[1].hash, height: 1, keyBlocks: [[0, GENESIS_HASH]],
  totalWork: String(BigInt(BLOCKS[0].difficulty) + BigInt(BLOCKS[1].difficulty)),
};
const ANCHORED = { [CHAIN_ID]: { ...NETWORKS[CHAIN_ID], pin: PIN } };
// A clock a minute past the recorded tip.
const NOW = Number(BigInt(BLOCKS[TIP].timestamp)) + 60;

test("this build lists the public test network: chain id, genesis and the chain constants of ghost-node", () => {
  const entry = networkOf(NETWORKS, CHAIN_ID);
  assert.ok(entry, "network 6777972 has an entry");
  assert.equal(networkOf(NETWORKS, 6_777_972n), entry, "found by the chain id as eth_chainId reads");
  assert.deepEqual({ ...entry.params }, GHOST_NODE_PARAMS);
  assert.equal(entry.genesisTimestamp, GENESIS_TIMESTAMP);
  assert.equal(entry.genesisHash, GENESIS_HASH);
  assert.equal(entry.pin, null, "the release must supply a checkpoint");
  assert.ok(Object.isFrozen(NETWORKS));
});

test("the fixture is the network's chain from its genesis, in 23-item headers", () => {
  assert.ok(TIP >= 20, "blocks 0 to 20 at least");
  BLOCKS.forEach((block, n) => assert.equal(Number(BigInt(block.number)), n));
  assert.equal(BLOCKS[0].hash, GENESIS_HASH);
  assert.equal(Number(BigInt(BLOCKS[0].timestamp)), GENESIS_TIMESTAMP);
  assert.equal(BigInt(BLOCKS[0].difficulty), BigInt(GHOST_NODE_PARAMS.startDifficulty));
  for (let n = 1; n <= TIP; n += 1) assert.equal(BLOCKS[n].parentHash, BLOCKS[n - 1].hash);
  for (const block of BLOCKS) {
    for (const name of ["coinLookupRoot", "dataLookupRoot", "coinMarkerRoot", "lookupDigest"]) {
      assert.match(block[name], /^0x[0-9a-f]{64}$/, `block ${block.number} has ${name}`);
    }
  }
  // Without the lookup fields, a recorded header is refused.
  const { lookupDigest: _digest, ...old } = BLOCKS[1];
  assert.throws(() => readHeader(old), /the header has no lookupDigest/);
});

test("the module's header chain at the entry's params adopts the recorded headers from genesis", async () => {
  const ghost = await loadModule();
  const entry = NETWORKS[String(CHAIN_ID)];
  const headers = BLOCKS.map((block) => ({ hash: fromHex(block.hash, 32), rlp: readHeader(block).rlp }));
  for (const { hash, rlp } of headers) assert.equal(toHex(ghost.keccak256(rlp)), toHex(hash), "each header hashes to its block hash");

  const start = ghost.chainStart({ params: entry.params, start: { header: headers[0].rlp } });
  assert.equal(toHex(start), GENESIS_HASH);
  const added = ghost.chainAdd({ now: NOW, headers: headers.slice(1) });
  assert.equal(added.refused, null);
  assert.equal(added.adopted, TIP);
  assert.equal(added.best.height, BigInt(TIP));
  assert.equal(toHex(added.best.hash), BLOCKS[TIP].hash);
  const work = BLOCKS.reduce((sum, block) => sum + BigInt(block.difficulty), 0n);
  assert.equal(added.best.work, work, "the total work is the sum of the recorded difficulties");

  // At other constants the same headers carry the wrong difficulty.
  ghost.chainStart({ params: { ...entry.params, halfLife: 1800 }, start: { header: headers[0].rlp } });
  const wrong = ghost.chainAdd({ now: NOW, headers: [headers[1]] });
  assert.equal(wrong.refused.why, "check");
  assert.match(wrong.refused.reason, /required difficulty/);
});

// A stand-in endpoint on the network that serves `blocks` and nothing but
// headers and their (empty) receipts.
function fixtureEndpoint(blocks, calls) {
  const answer = (method, params) => {
    calls.push(method);
    if (method === "eth_chainId") return { result: `0x${CHAIN_ID.toString(16)}` };
    if (method === "eth_blockNumber") return { result: blocks.at(-1).number };
    if (method === "eth_getBlockByNumber") {
      const n = params[0] === "latest" ? blocks.length - 1 : Number(BigInt(params[0]));
      return { result: blocks[n] ?? null };
    }
    if (method === "eth_getBlockReceipts") return { result: blocks.some((b) => b.hash === params[0]) ? [] : null };
    return { error: { code: -32601, message: `the stand-in serves no ${method}` } };
  };
  const fetch = async (_url, { body }) => {
    const { id, method, params } = JSON.parse(body);
    return new Response(JSON.stringify({ jsonrpc: "2.0", id, ...answer(method, params) }), { headers: { "content-type": "application/json" } });
  };
  return fetch;
}

// A trusted start drawn from the real chain, with both public reads local.
function flowOn(blocks, { first = blocks, other = blocks, clock = () => NOW, networks = ANCHORED, onRead } = {}) {
  const saves = [];
  const calls = [];
  const headerStore = {
    async load() {
      return [];
    },
    async save(key, records) {
      saves.push({ key, records });
    },
    async clear() {},
  };
  const prover = nodeProver();
  const primary = fixtureEndpoint(blocks, calls);
  const witness = fixtureEndpoint(first, calls);
  const second = fixtureEndpoint(other, calls);
  const checks = [];
  const fetch = async (url, init) => {
    if (!PUBLIC_ENDPOINTS.includes(url)) return primary(url, init);
    const { method, params } = JSON.parse(init.body);
    checks.push({ url, method, params, redirect: init.redirect, credentials: init.credentials });
    onRead?.(url, method);
    if (url !== PUBLIC_ENDPOINTS[1]) return witness(url, init);
    if (!other) throw new Error("unavailable");
    return second(url, init);
  };
  const flow = createFlow({ prover, fetch, networks, headerStore, clock, sleep: async () => {} });
  return { flow, prover, saves, calls, checks };
}

test("the page checks from a real checkpoint and requires both public nodes", async () => {
  const { flow, prover, saves, calls, checks } = flowOn(BLOCKS);
  try {
    const { key } = await prover.request("newKey");
    // The checked pin has pristine coin roots. All 23 subsequent
    // headers have empty receipt roots, so this is a complete balance
    // check even though the stand-in serves no historical tree pages.
    const balance = await flow.summonOpen(key);
    assert.equal(balance.status, "not-found");
    assert.deepEqual(balance.coins, []);
    assert.ok(!calls.some((method) => method.startsWith("ghost_")), "no historical tree requests");
    assert.equal(flow.state.chainRefused, null);
    assert.equal(saves.length, 1, "the adopted headers are saved once");
    assert.equal(saves[0].key, `${CHAIN_ID}:${PIN.hash}`, "kept for this network from its checkpoint");
    assert.deepEqual(new Set(checks.map((c) => c.url)), new Set(PUBLIC_ENDPOINTS));
    for (const { method, params, redirect, credentials } of checks) {
      assert.equal(redirect, "error");
      assert.equal(credentials, "omit");
      assert.ok(["eth_chainId", "eth_getBlockByNumber"].includes(method));
      assert.deepEqual(params, method === "eth_chainId" ? [] : ["latest", false]);
    }
    assert.deepEqual(
      saves[0].records.map((r) => r.hash),
      BLOCKS.slice(2).map((b) => b.hash),
      "blocks 2 to the tip, all adopted",
    );
  } finally {
    prover.terminate();
  }
});

test("a recorded header with an altered seal is refused: no confirmations", async () => {
  const altered = structuredClone(BLOCKS);
  const n = 7;
  altered[n].nonce = `0x${(BigInt(altered[n].nonce) ^ 1n).toString(16).padStart(16, "0")}`;
  const { flow, prover, saves } = flowOn(altered);
  try {
    const { key } = await prover.request("newKey");
    // The block's hash no longer recomputes from its header.
    await assert.rejects(flow.summonOpen(key), new RegExp(`header of block ${n} does not hash to the block hash`));
    assert.equal(saves.length, 0, "nothing is saved");

    // Rehashed to match, the seal itself fails.
    const { flow: second, prover: other, saves: saved } = flowOn(rehashed(altered, n, await loadModule()));
    try {
      await assert.rejects(second.summonOpen(key), (err) => {
        assert.ok(err.message.startsWith(POW_FAILED), err.message);
        assert.match(err.message, new RegExp(`block ${n}: the seal's hash is above the target`));
        return true;
      });
      assert.match(second.state.chainRefused, /shows no confirmations/);
      assert.equal(saved.length, 0);
    } finally {
      other.terminate();
    }
  } finally {
    prover.terminate();
  }
});

// `blocks` with the hash of block `n` recomputed from its fields, and the
// parent hashes above it relinked and rehashed.
function rehashed(blocks, n, ghost) {
  const out = structuredClone(blocks);
  for (let i = n; i < out.length; i += 1) {
    if (i > n) out[i].parentHash = out[i - 1].hash;
    out[i].hash = toHex(ghost.keccak256(readHeader(out[i]).rlp));
  }
  return out;
}

test("elapsed time and verified work bound acceptance even at a plausible height", () => {
  const net = ANCHORED[CHAIN_ID];
  const start = readHeader(BLOCKS[1]).values;
  const work = BigInt(net.pin.totalWork);
  const timestamp = start.timestamp + BigInt(net.params.halfLife * 2);
  const discounted = requiredDifficulty(net.params, net.genesisTimestamp, 2, timestamp);
  assert.ok(discounted < start.difficulty / 2n);
  assert.throws(() => checkTipWork(start, net, { timestamp }, work + discounted, timestamp), /too little checked work/);
  const periods = (timestamp - start.timestamp - BigInt(net.params.futureDrift)) / BigInt(net.params.blockTime);
  const floor = (start.difficulty * periods + 3n) / 4n;
  assert.throws(() => checkTipWork(start, net, { timestamp }, work + floor - 1n, timestamp), /too little/);
  checkTipWork(start, net, { timestamp }, work + floor, timestamp);
  assert.throws(() => checkTipWork(start, net, { timestamp: timestamp - 601n }, work + floor, timestamp), /out of date/);
  assert.throws(() => checkTipWork(start, net, { timestamp }, work + floor, timestamp + 86400n), /checkpoint/);
});

test("a witness may lead by at most two linked blocks", async () => {
  for (const lead of [1, 2, 3]) {
    const blocks = BLOCKS.slice(0, -lead);
    const { flow, prover, saves, checks } = flowOn(blocks, { other: BLOCKS });
    try {
      const { key } = await prover.request("newKey");
      if (lead > 2) {
        await assert.rejects(flow.summonOpen(key), /cannot confirm the same recent block/);
        assert.equal(saves.length, 0);
      } else {
        assert.equal((await flow.summonOpen(key)).status, "not-found");
        assert.equal(saves.at(-1).records.at(-1).hash, blocks.at(-1).hash);
      }
      const reads = checks.filter((r) => r.url === PUBLIC_ENDPOINTS[1] && r.method === "eth_getBlockByNumber");
      assert.ok(reads.some((r) => r.params[0] === "latest"));
      const parents = reads.filter((r) => r.params[0] !== "latest");
      if (lead === 2) {
        assert.ok(parents.length > 0);
        for (const parent of parents) assert.deepEqual(parent.params, [BLOCKS.at(-2).number, false]);
      } else {
        assert.equal(parents.length, 0);
      }
    } finally {
      prover.terminate();
    }
  }
});

test("a common selected header does not excuse conflicting public children", async () => {
  const ghost = await loadModule();
  const selected = BLOCKS.slice(0, -2);
  for (const [a, b, changed] of [[1, 1, 1], [2, 1, 1], [1, 2, 1], [2, 2, 2], [2, 2, 1]]) {
    const first = BLOCKS.slice(0, selected.length + a);
    const branch = structuredClone(BLOCKS.slice(0, selected.length + b));
    const n = selected.length + changed - 1;
    branch[n].gasUsed = "0x123";
    // Fully linked public observations, never fed to the seal checker.
    const other = rehashed(branch, n, ghost);
    const { flow, prover, checks, saves } = flowOn(selected, { first, other });
    try {
      const { key } = await prover.request("newKey");
      await assert.rejects(flow.summonOpen(key), /cannot confirm the same recent block/);
      assert.equal(saves.length, 0);
      assert.equal(checks.length, 4 + Number(a === 2) + Number(b === 2));
    } finally {
      prover.terminate();
    }
  }
});

test("an overlapping pair with different lengths does not count unchecked extensions", async () => {
  const selected = BLOCKS.slice(0, -2);
  const { flow, prover, saves, checks } = flowOn(selected, { first: BLOCKS, other: BLOCKS.slice(0, -1) });
  try {
    const { key } = await prover.request("newKey");
    assert.equal((await flow.summonOpen(key)).status, "not-found");
    assert.equal(saves.at(-1).records.at(-1).hash, selected.at(-1).hash);
    const before = checks.length;
    await flow.summonRefresh();
    // Refresh must agree both before checking the history and again
    // before opening notes. Neither reading may adopt an unchecked lead.
    const reads = checks.slice(before);
    assert.equal(reads.length, 10);
    for (const round of [reads.slice(0, 5), reads.slice(5)]) {
      for (const [i, url] of PUBLIC_ENDPOINTS.entries()) {
        const expected = [["eth_chainId", []], ["eth_getBlockByNumber", ["latest", false]]];
        if (i === 0) expected.push(["eth_getBlockByNumber", [BLOCKS.at(-2).number, false]]);
        assert.deepEqual(round.filter((r) => r.url === url).map((r) => [r.method, r.params]), expected);
      }
    }
    assert.equal(saves.at(-1).records.at(-1).hash, selected.at(-1).hash);
  } finally {
    prover.terminate();
  }
});

test("a resumed page must have a fresh reading even with a checked matching tip", async () => {
  let now = NOW;
  let suspend = false;
  const { flow, prover, saves } = flowOn(BLOCKS, {
    clock: () => now,
    onRead: (url, method) => {
      if (suspend && url === PUBLIC_ENDPOINTS[1] && method === "eth_getBlockByNumber") now += 31;
    },
  });
  try {
    const { key } = await prover.request("newKey");
    await flow.summonOpen(key);
    suspend = true;
    await assert.rejects(flow.summonRefresh(), /cannot confirm the same recent block/);
    suspend = false;
    now = Number(BigInt(BLOCKS.at(-1).timestamp)) + 330;
    await flow.summonRefresh();
    assert.equal(flow.state.chainRefused, null);
    now++;
    await assert.rejects(flow.summonRefresh(), /cannot confirm the same recent block/);
    assert.equal(saves.length, 1);
  } finally {
    prover.terminate();
  }
});

test("bounds apply to every linked header and the full observation interval", () => {
  const [tip, one, two] = BLOCKS.slice(-3).map(raw => {
    const { values } = readHeader(raw);
    return { ...values, number: Number(values.number), hash: fromHex(raw.hash, 32) };
  });
  const at = Number(tip.timestamp);
  const check = (path, begin = at, end = at) => coherentHeads(tip, [[one], path], begin, end, 30);
  assert.ok(check([one, two], at, at + 30));
  assert.ok(!check([one], at, at + 31));
  assert.ok(!check([one], at, at - 1));
  assert.ok(!check([one, two, two]));
  assert.ok(!check([{ ...one, timestamp: tip.timestamp }]));
  assert.ok(!check([one, { ...two, timestamp: one.timestamp }]));
  assert.ok(!check([one, { ...two, timestamp: tip.timestamp + 31n }]));
  assert.ok(check([one, { ...two, timestamp: tip.timestamp + 30n }]));
  assert.ok(!check([one, { ...two, parentHash: tip.hash }]));
  assert.ok(!check([one, { ...two, number: two.number + 1 }]));
});

test("no single endpoint can supply a confirmation, even with a saved checkpoint", async (t) => {
  const other = structuredClone(BLOCKS);
  other.at(-1).gasUsed = "0x123";
  for (const peer of [null, other, BLOCKS.slice(0, -1)]) {
    const { flow, prover, saves, checks } = flowOn(BLOCKS, { other: peer });
    t.after(() => prover.terminate());
    const { key } = await prover.request("newKey");
    await assert.rejects(flow.summonOpen(key), /cannot confirm the same recent block/);
    assert.ok(flow.state.chainRefused);
    assert.ok(checks.some((c) => c.url === PUBLIC_ENDPOINTS[1]));
    assert.equal(saves.length, 0);
  }
});

test("a stale checkpoint is refused before a node can offer a short history", async (t) => {
  const { flow, prover, saves, calls } = flowOn(BLOCKS, { clock: () => NOW + 86400 });
  t.after(() => prover.terminate());
  const { key } = await prover.request("newKey");
  await assert.rejects(flow.summonOpen(key), /latest checkpoint/);
  assert.equal(calls.filter((m) => m === "eth_getBlockByNumber").length, 1);
  assert.equal(saves.length, 0);
});

test("the publisher refuses stale starts and stalled networks before deployment", async () => {
  const at = BigInt(BLOCKS[1].timestamp);
  const now = BigInt(NOW);
  const fetch = async (_url, { body }) => {
    const [{ id, method, params }] = JSON.parse(body);
    assert.equal(method, "eth_getBlockByNumber");
    assert.deepEqual(params, ["latest", false]);
    return Response.json([{ id, result: BLOCKS.at(-1) }]);
  };
  const check = (time) => requireFreshPublisher(fetch, PUBLIC_ENDPOINTS, ANCHORED[CHAIN_ID], PIN, at, time);
  await check(now);
  await assert.rejects(check(now + 601n), /no recent tip/);
  await assert.rejects(check(now + 32000n), /stale publisher checkpoint/);
});

// The pinned start of the public test network: scripts/make-pin.mjs takes a
// pin from a node's headers (each hash, parent link and difficulty, from
// genesis) and checks the other nodes agree; a build may ship one (this one
// ships none for 6777972, whose chain starts at its new genesis), and the
// deploy serves a fresher one as pin.json, which the page takes when it is
// newer (header.mjs, withServedPin and loadNetworks). From a
// pin the page seal-checks only the headers after it, and when it is far
// behind it says how many it has checked.

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";

import { toHex } from "../src/bytes.mjs";
import { DEFAULT_COMMIT_ENTRY, createFlow, headersStage, keccak256, readingStage } from "../src/flow.mjs";
import { EPOCH_BLOCKS, NETWORKS, SERVED_PIN_URL, checkpointKeys, loadNetworks, readHeader, withServedPin } from "../src/header.mjs";
import { HEADER_BATCH, PUBLIC_ENDPOINTS } from "../src/rpc.mjs";
import { checkPin, makePin, publisherStart } from "../scripts/make-pin.mjs";
import { loadModule, nodeProver, openTestWallet } from "./support/env.mjs";
import { FAKE_CHAIN_ID, startFakeNode } from "./support/fake-node.mjs";

const ID = String(FAKE_CHAIN_ID);

function answersFor(key, positions) {
  const groups = key.split(" ");
  return positions.map((p) => groups[p - 1]);
}

async function vanish(flow, amount = "1") {
  const key = await flow.vanishStart(amount);
  const sent = await flow.vanishCheck(answersFor(key, flow.vanishSaved()));
  return { key, sent };
}

// The pin `node.networks({ pinAt })` names, in make-pin's form.
function expectedPin(node, height) {
  const { pin } = node.networks({ pinAt: height })[ID];
  return {
    chainId: ID,
    hash: pin.hash.toLowerCase(),
    height,
    totalWork: String(pin.totalWork),
    keyBlocks: pin.keyBlocks.map(([h, hash]) => [h, hash.toLowerCase()]),
  };
}

// A prover that records the hash of every header given to the worker's
// chain with its seal checked (chainAdd), and each chainStart.
function recordingProver() {
  const inner = nodeProver();
  const sealed = [];
  const starts = [];
  return {
    sealed,
    starts,
    restores: 0,
    request(op, args, onProgress) {
      if (op === "restore") this.restores += 1;
      if (op === "chainAdd") for (const { hash } of args.headers) sealed.push(toHex(hash));
      if (op === "chainStart") starts.push(args.start);
      return inner.request(op, args, onProgress);
    },
    terminate: () => inner.terminate(),
  };
}

// A fetch that serves `pin` as the page's pin.json and passes every other
// request on.
const servingPin = (pin) => (url, init) =>
  String(url) === SERVED_PIN_URL.href
    ? Promise.resolve(new Response(JSON.stringify(pin), { headers: { "content-type": "application/json" } }))
    : fetch(url, init);

// --- make-pin against a node ---

test("make-pin walks the node's headers from genesis and gives the pin its table names", async () => {
  const ghost = await loadModule();
  const node = await startFakeNode({ ghost, commitEntry: DEFAULT_COMMIT_ENTRY });
  try {
    node.foreignCommits(2);
    node.mineTo(20);
    const pin = await makePin({ endpoints: [node.url], networks: node.networks(), depth: 5 });
    assert.deepEqual(pin, expectedPin(node, 15));
    assert.deepEqual(await checkPin({ endpoints: [node.url], networks: node.networks(), pin, chainId: ID }), pin);
    await assert.rejects(
      checkPin({ endpoints: [node.url], networks: node.networks(), pin: { ...pin, totalWork: String(BigInt(pin.totalWork) + 1n) }, chainId: ID }),
      /the pin differs from the nodes' headers/,
    );
    await assert.rejects(
      checkPin({ endpoints: [node.url], networks: node.networks(), pin: { ...pin, hash: toHex(new Uint8Array(32).fill(1)) }, chainId: ID }),
      /the pin differs/,
    );
  } finally {
    await node.close();
  }
});

test("make-pin refuses a header that does not hash, another genesis, and a node that disagrees", async () => {
  const ghost = await loadModule();
  const node = await startFakeNode({ ghost, commitEntry: DEFAULT_COMMIT_ENTRY, genesisTime: 1_760_000_000 });
  const other = await startFakeNode({ ghost, commitEntry: DEFAULT_COMMIT_ENTRY, genesisTime: 1_760_000_600 });
  try {
    node.mineTo(20);
    other.mineTo(20);
    const networks = node.networks();
    await assert.rejects(makePin({ endpoints: [node.url, other.url], networks, depth: 5 }), /disagrees: its block/);

    node.dishonest.header = (json) => (json.number === "0x7" ? { ...json, gasUsed: "0x1" } : json);
    await assert.rejects(makePin({ endpoints: [node.url], networks, depth: 5 }), /block 7 does not hash to the hash the node returned/);
    node.dishonest.header = null;

    // The other node's chain is not this build's genesis.
    await assert.rejects(makePin({ endpoints: [other.url], networks, depth: 5 }), /block 0 is not this build's genesis/);
  } finally {
    await node.close();
    await other.close();
  }
});

// --- The flow from a pin ---

test("from a served pin, only the headers after it are seal-checked, and a Vanish reaches Done", async () => {
  const ghost = await loadModule();
  const node = await startFakeNode({ ghost, commitEntry: DEFAULT_COMMIT_ENTRY });
  node.foreignCommits(2);
  node.mineTo(30);
  const pin = await makePin({ endpoints: [node.url], networks: node.networks(), depth: 6 });
  const prover = recordingProver();
  // The build's table has no pin for this network: the served one is used.
  const flow = createFlow({
    prover,
    fetch: servingPin(pin),
    servedPin: true,
    endpoint: node.url,
    networks: node.networks(),
    pollMs: 5,
    maxPolls: 20,
    sleep: async () => node.mine(),
  });
  try {
    await openTestWallet(flow, node);
    const { sent } = await vanish(flow);
    assert.equal(sent.ok, true);
    assert.equal(flow.state.vanish.stage, "done");
    assert.deepEqual(
      prover.starts.map((s) => s.height),
      [pin.height],
      "the chain starts at the pin",
    );
    const numberOf = new Map(node.blocks.map((b, n) => [toHex(b.hash), n]));
    const numbers = prover.sealed.map((h) => numberOf.get(h));
    assert.deepEqual(
      numbers,
      Array.from({ length: node.tip() - pin.height }, (_, i) => pin.height + 1 + i),
      "every header after the pin, once each, and none at or below it",
    );
  } finally {
    prover.terminate();
    await node.close();
  }
});

test("far behind its pin, the sync says how many headers it has read and checked", async () => {
  const ghost = await loadModule();
  const node = await startFakeNode({ ghost, commitEntry: DEFAULT_COMMIT_ENTRY });
  node.foreignCommits(2);
  node.mineTo(90);
  const prover = nodeProver();
  const stages = [];
  const flow = createFlow({
    prover,
    endpoint: node.url,
    networks: node.networks({ pinAt: 1 }),
    sealCheckBound: 40,
    pollMs: 5,
    maxPolls: 20,
    sleep: async () => node.mine(),
    onChange: (state) => {
      const stage = state.progress && state.progress.stage;
      if (stage && stages.at(-1) !== stage) stages.push(stage);
    },
  });
  try {
    await openTestWallet(flow, node);
    const { sent } = await vanish(flow);
    assert.equal(sent.ok, true);
    const total = stages.map((s) => /^checking headers: \d+ of (\d+)$/.exec(s)).find(Boolean);
    assert.ok(total, `a checking stage is shown: ${stages.join(" | ")}`);
    const n = Number(total[1]);
    assert.ok(n > 40, "only past the bound");
    for (let checked = 0; checked < n; checked += 32) assert.ok(stages.includes(headersStage(checked, n)), `${checked} of ${n}`);
    assert.ok(stages.includes(readingStage(64)), stages.join(" | "));
  } finally {
    prover.terminate();
    await node.close();
  }
});

test("the Vanish card says how many headers are checked, in fixed words", () => {
  const source = readFileSync(new URL("../src/app.mjs", import.meta.url), "utf8");
  const fn = /^function sentCheckingLine\(stage\) \{[\s\S]*?^\}$/m.exec(source);
  assert.ok(fn, "app.mjs has sentCheckingLine");
  const sentCheckingLine = new Function(`${fn[0]}\nreturn sentCheckingLine;`)();
  assert.equal(sentCheckingLine(headersStage(1024, 2300)), "Sent. Checking block headers: 1,024 of 2,300…");
  assert.equal(sentCheckingLine(readingStage(640)), "Sent. Reading block headers: 640 so far…");
  assert.equal(sentCheckingLine("checking the block"), "Sent. Checking the block that holds it…");
});

// --- This build's pin and the served one ---

test("a missing confirmation checkpoint refuses the public test network before any historical read", async () => {
  const net = NETWORKS["6777972"];
  assert.equal(net.genesisHash, "0x7c89bbc7eaa62e1924c31cad47fa0d00228bd1c88af64a720ce7882e2783605f");
  assert.equal(net.pin, null);

  const ghost = await loadModule();
  const node = await startFakeNode({ ghost, commitEntry: DEFAULT_COMMIT_ENTRY, chainId: 6777972n });
  const prover = nodeProver();
  const flow = createFlow({ prover, endpoint: node.url, networks: NETWORKS });
  try {
    await openTestWallet(flow, node);
    const key = await flow.vanishStart("1");
    const from = node.requests.length;
    await assert.rejects(flow.summonOpen(key), /latest checkpoint/);
    const asked = node.requests
      .slice(from)
      .filter((r) => r.method === "eth_getBlockByNumber")
      .map((r) => r.params[0]);
    assert.deepEqual(asked, []);
  } finally {
    prover.terminate();
    await node.close();
  }
});

test("a served pin is taken only when well formed and newer than the build's", async () => {
  // This build has no pin for 6777972: any well-formed served pin is newer.
  const fromGenesis = NETWORKS["6777972"];
  assert.equal(fromGenesis.pin, null);
  const unpinned = withServedPin(NETWORKS, {
    chainId: "6777972",
    hash: toHex(new Uint8Array(32).fill(7)),
    height: 3,
    totalWork: "99",
    keyBlocks: [[0, fromGenesis.genesisHash]],
  });
  assert.equal(unpinned["6777972"].pin.height, 3);

  // Against a table that holds a pin, as a build with one does.
  const PINNED = Object.freeze({
    "6777972": Object.freeze({
      ...fromGenesis,
      pin: Object.freeze({
        hash: toHex(new Uint8Array(32).fill(5)),
        height: 39936,
        totalWork: "540486799",
        keyBlocks: Object.freeze(
          Array.from({ length: Math.ceil(39936 / EPOCH_BLOCKS) }, (_, i) => [
            i * EPOCH_BLOCKS,
            i === 0 ? fromGenesis.genesisHash : toHex(new Uint8Array(32).fill(0x40 + i)),
          ]),
        ),
      }),
    }),
  });
  const base = PINNED["6777972"];
  const height = base.pin.height + 2 * EPOCH_BLOCKS + 5;
  const keyBlocks = Array.from({ length: Math.ceil(height / EPOCH_BLOCKS) }, (_, i) => [
    i * EPOCH_BLOCKS,
    i === 0 ? base.genesisHash : toHex(new Uint8Array(32).fill(i)),
  ]);
  const good = { chainId: "6777972", hash: toHex(new Uint8Array(32).fill(9)), height, totalWork: "123456789012", keyBlocks };
  const taken = withServedPin(PINNED, good);
  assert.notEqual(taken, PINNED);
  assert.equal(taken["6777972"].pin.height, height);
  assert.equal(taken["6777972"].genesisHash, base.genesisHash);
  assert.equal(PINNED["6777972"].pin.height, base.pin.height, "the table is left as it is");

  const refused = {
    "older": { ...good, height: base.pin.height - 1, keyBlocks: keyBlocks.slice(0, Math.ceil((base.pin.height - 1) / EPOCH_BLOCKS)) },
    "the same height": { ...good, height: base.pin.height, keyBlocks: keyBlocks.slice(0, Math.ceil(base.pin.height / EPOCH_BLOCKS)) },
    "another network": { ...good, chainId: "1" },
    "a short hash": { ...good, hash: "0x1234" },
    "no work": { ...good, totalWork: "0" },
    "a number for the work": { ...good, totalWork: 5 },
    "a missing key block": { ...good, keyBlocks: keyBlocks.slice(1) },
    "another genesis": { ...good, keyBlocks: [[0, toHex(new Uint8Array(32).fill(0xee))], ...keyBlocks.slice(1)] },
    "a key block off the epoch": { ...good, keyBlocks: [...keyBlocks.slice(0, -1), [keyBlocks.at(-1)[0] + 1, keyBlocks.at(-1)[1]]] },
    "not an object": "pin",
    "nothing": null,
  };
  for (const [what, served] of Object.entries(refused)) assert.equal(withServedPin(PINNED, served), PINNED, what);

  const respond = (status, body) => async () => new Response(body, { status });
  assert.equal((await loadNetworks({ networks: PINNED, fetch: respond(200, JSON.stringify(good)) }))["6777972"].pin.height, height);
  assert.equal(await loadNetworks({ networks: PINNED, fetch: respond(404, "") }), PINNED, "no pin.json");
  assert.equal(await loadNetworks({ networks: PINNED, fetch: respond(200, "not json") }), PINNED, "a malformed one");
  assert.equal(
    await loadNetworks({
      networks: PINNED,
      fetch: async () => {
        throw new Error("offline");
      },
    }),
    PINNED,
    "a failed fetch",
  );
});

// Use the public read path without sending any requests outside the fixture.
function publicReads(node, change = () => {}) {
  return {
    endpoint: PUBLIC_ENDPOINTS[0],
    fetch: async (url, init) => {
      assert.equal(url, PUBLIC_ENDPOINTS[0]);
      const response = await fetch(node.url, init);
      const calls = JSON.parse(init.body);
      if (!Array.isArray(calls)) return response;
      const answers = await response.json();
      change(answers, Number(calls[0].params[0]));
      return new Response(JSON.stringify(answers.reverse()));
    },
  };
}

test("pre-pin public reads check heights, hashes, batch boundaries and both anchors before opening any note", async () => {
  const ghost = await loadModule();
  const node = await startFakeNode({ ghost, commitEntry: DEFAULT_COMMIT_ENTRY });
  const prover = recordingProver();
  try {
    const key = ghost.newKey(new Uint8Array(32).fill(7));
    const pinAt = HEADER_BATCH + 5;
    node.foreignCommits(1);
    node.mineTo(pinAt + 4);
    const batches = [];
    let change = () => {};
    const flow = createFlow({
      prover,
      networks: node.networks({ pinAt }),
      ...publicReads(node, (answers, first) => {
        batches.push([first, answers.length]);
        change(answers, first);
      }),
    });
    function rehash({ result }) {
      result.extraData = "0xabcd";
      result.hash = toHex(keccak256(readHeader(result).rlp));
    }
    for (const [first, mutate, reason] of [
      [0, (a) => rehash(a[0]), /genesis hash/],
      [0, (a) => rehash(a.at(-1)), /does not follow block/],
      [HEADER_BATCH, (a) => a.pop(), /incomplete header batch/],
      [HEADER_BATCH, (a) => { a[0].result = null; }, /no block/],
      [HEADER_BATCH, (a) => { a[0].result = a[1].result; }, /returned block/],
      [HEADER_BATCH, (a) => { a[0].result.hash = a[1].result.hash; }, /does not hash/],
      [HEADER_BATCH, (a) => rehash(a.at(-1)), /pinned start block/],
    ]) {
      change = (a, at) => { if (first === at) mutate(a); };
      await assert.rejects(flow.summonOpen(key), reason);
      assert.equal(prover.restores, 0);
    }
    change = () => {};
    batches.length = 0;
    assert.equal((await flow.summonOpen(key)).status, "not-found");
    assert.deepEqual(batches, [[0, HEADER_BATCH], [HEADER_BATCH, 5]], "no partial answer cached");
    assert.equal(prover.restores, 1);
    assert.deepEqual(prover.sealed, node.blocks.slice(pinAt + 1).map((b) => toHex(b.hash)));
    await flow.summonOpen(key);
    assert.equal(batches.length, 2, "fully validated range reused");
  } finally {
    prover.terminate();
    await node.close();
  }
});

test("from a pinned start, pre-pin spent markers and notes are still authenticated from genesis", async () => {
  const ghost = await loadModule();
  const node = await startFakeNode({ ghost, commitEntry: DEFAULT_COMMIT_ENTRY });
  const prover = recordingProver();
  const RECIPIENT = "0x2222222222222222222222222222222222222222";
  try {
    // Commit and partially reveal a coin before the pinned block height.
    const setupFlow = createFlow({
      prover,
      endpoint: node.url,
      networks: node.networks(),
      pollMs: 5,
      maxPolls: 20,
      sleep: async () => node.mine(),
    });
    await openTestWallet(setupFlow, node);
    node.foreignCommits(1);
    const { key } = await vanish(setupFlow, "1");
    node.mineTo(node.tip() + 36);
    const opened = await setupFlow.summonOpen(key);
    assert.equal(opened.status, "unclaimed");
    await setupFlow.summonReveal({ amount: "0.9", recipient: RECIPIENT });
    // Now advance past the spend and build a pin AFTER both the commit and the reveal.
    node.mineTo(node.tip() + 10);
    const pinHeight = node.tip() - 4;
    assert.ok(pinHeight > node.reveals[0].block, "pin is strictly after the spend block");

    // Scan from a fresh flow starting at `pinHeight`: it must NOT seal-check
    // pre-pin headers, yet MUST authenticate pre-pin receipts from genesis so
    // the pre-pin spend is seen (and no spent marker is dropped).
    for (const transport of [{ endpoint: node.url }, publicReads(node)]) {
      const pinnedProver = recordingProver();
      const pinnedFlow = createFlow({
        prover: pinnedProver,
        ...transport,
        networks: node.networks({ pinAt: pinHeight }),
        pollMs: 5,
        maxPolls: 20,
        sleep: async () => node.mine(),
      });
      try {
        const state = await pinnedFlow.summonOpen(key);
        assert.equal(state.status, "unclaimed", "partial spend leaves the remainder unspent");
        assert.equal(state.coins.filter((c) => c.spent).length, 1, "pre-pin spent marker is recognized");
        assert.equal(state.current.number, 1n, "pre-pin spent coin 0 is not shown as unspent");

        // Tampering with a pre-pin note served by the node must be caught against
        // the pre-pin block receipts rather than blindly trusted.
        // Append after the pin so the page containing this old note must
        // be read from the endpoint again even on a warm session.
        node.foreignCommits(1);
        const savedNote = node.leaves[1].note.slice();
        node.leaves[1].note[10] ^= 0xff;
        await assert.rejects(
          pinnedFlow.summonOpen(key),
          /the endpoint's coin tree does not match the block receipts/,
          "tampered pre-pin note is refused",
        );
        node.leaves[1].note.set(savedNote);
      } finally {
        pinnedProver.terminate();
      }
    }
  } finally {
    prover.terminate();
    await node.close();
  }
});

test("make-pin enforces ASERT difficulty, prior-pin continuity, and multi-endpoint quorum", async () => {
  const ghost = await loadModule();
  const node = await startFakeNode({ ghost, commitEntry: DEFAULT_COMMIT_ENTRY });
  try {
    node.mineTo(20);
    const networks = node.networks();
    const pin10 = await makePin({ endpoints: [node.url], networks, depth: 10 });
    assert.equal(pin10.height, 10);

    // Advancing from priorPin succeeds; rolling back or diverging is refused.
    const pin15 = await makePin({ endpoints: [node.url], networks, depth: 5, priorPin: pin10 });
    assert.equal(pin15.height, 15);
    await assert.rejects(
      makePin({ endpoints: [node.url], networks, depth: 12, priorPin: pin10 }),
      /refusing rollback/,
    );
    await assert.rejects(
      makePin({ endpoints: [node.url], networks, depth: 5, priorPin: { ...pin10, hash: `0x${"11".repeat(32)}` } }),
      /disagrees with prior pin/,
    );

    // Quorum enforcement: 2 endpoints configured, 1 unreachable -> fails when minAgreed defaults to 2.
    await assert.rejects(
      makePin({ endpoints: [node.url, "http://127.0.0.1:1"], networks, depth: 5 }),
      /only 1 of 2 endpoints agreed/,
    );

    // Tampered ASERT difficulty with a valid self-consistent header hash must be
    // rejected by makePin's ASERT check.
    node.dishonest.header = (json) => {
      if (json.number !== "0x3") return json;
      const forged = { ...json, difficulty: `0x${(BigInt(json.difficulty) + 1n).toString(16)}` };
      forged.hash = toHex(keccak256(readHeader(forged).rlp));
      return forged;
    };
    await assert.rejects(makePin({ endpoints: [node.url], networks, depth: 5 }), /does not match ASERT required difficulty/);
    node.dishonest.header = null;

    // Non-monotonic timestamp with a valid self-consistent header hash must be
    // rejected.
    let block2Ts = null;
    node.dishonest.header = (json) => {
      if (json.number === "0x2") block2Ts = json.timestamp;
      if (json.number !== "0x3") return json;
      const forged = { ...json, timestamp: block2Ts };
      forged.hash = toHex(keccak256(readHeader(forged).rlp));
      return forged;
    };
    await assert.rejects(makePin({ endpoints: [node.url], networks, depth: 5 }), /is not after parent timestamp/);
    node.dishonest.header = null;
  } finally {
    await node.close();
  }
});

test("a compact pin covers every possible earlier seal key across the epoch lag", () => {
  const genesis = NETWORKS["6777972"].genesisHash;
  for (const height of [1, 8192, 8193, 8448, 8449, 49152, 49153, 49408, 5_256_000, 525_600_000]) {
    const needed = checkpointKeys(height);
    assert.ok(needed.length <= 3);
    const keyBlocks = needed.map((n) => [n, n ? "0x" + "ab".repeat(32) : genesis]);
    const pin = { height, chainId: "6777972", hash: "0x" + "ee".repeat(32), totalWork: "12345", keyBlocks };
    assert.deepEqual(withServedPin(NETWORKS, pin)["6777972"].pin.keyBlocks, keyBlocks);
    for (let next = height + 1; next <= height + 2 * EPOCH_BLOCKS; ++next) {
      const seed = Math.max(0, Math.floor((next - 257) / EPOCH_BLOCKS)) * EPOCH_BLOCKS;
      if (seed < height) assert.ok(needed.includes(seed));
    }
    for (const [index] of keyBlocks.entries()) {
      assert.equal(withServedPin(NETWORKS, { ...pin, keyBlocks: keyBlocks.filter((_, i) => i !== index) }), NETWORKS);
    }
    if (needed.length === 3) {
      assert.equal(withServedPin(NETWORKS, { ...pin, keyBlocks: [keyBlocks[0], keyBlocks[2], keyBlocks[2]] }), NETWORKS);
    }
  }
});

test("a reviewed bootstrap replaces an old publisher artifact and refuses a conflict at equal height", () => {
  const start = {
    chainId: "6777972", height: 40, hash: "0x" + "65".repeat(32), totalWork: "300000",
    keyBlocks: [[0, NETWORKS["6777972"].genesisHash]],
  };
  const next = { ...start, height: 41, hash: "0x" + "33".repeat(32), totalWork: "310000" };
  assert.deepEqual(publisherStart(start, next), next);
  assert.deepEqual(publisherStart(next, start), next);
  assert.deepEqual(publisherStart(start, start), start);
  assert.throws(() => publisherStart(start, { ...start, hash: next.hash }), /conflicting/);
  assert.throws(() => publisherStart(start, { ...start, totalWork: "1" }), /conflicting/);
  assert.throws(() => publisherStart(start, { ...next, keyBlocks: [] }), /invalid/);
});

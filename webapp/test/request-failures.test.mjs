import assert from "node:assert/strict";
import test from "node:test";

import { checkCoinBlockRoots, createFlow } from "../src/flow.mjs";
import { HEADER_FIELDS } from "../src/header.mjs";
import { CHAIN_ID, fixtureEndpoint } from "./support/public-testnet.mjs";
import { createHeaderStore } from "../src/header-store.mjs";
import { popupConnector } from "../src/popup-wallet.mjs";
import { browserProver, createProver, isWorkerTimeout, WORKER_TIMEOUT_MS } from "../src/prover.mjs";
import { createBlockSets, drawBlocks } from "../src/receipts-at.mjs";
import { createRpc } from "../src/rpc.mjs";
import { loadThreadedExports } from "../src/threads.mjs";
import { Ghost } from "../src/wasm.mjs";
import { createWorker } from "../src/worker-core.mjs";

test("an older digit request cannot replace a newer words view", async () => {
  const { promise, resolve } = Promise.withResolvers();
  const flow = createFlow({ prover: { request: () => promise } });
  const holder = { stage: "shown", key: "example", view: "words", digits: null };
  flow.state.vanish = holder;
  const pending = flow.vanishView("digits");
  assert.equal(await flow.vanishView("words"), holder.key);
  resolve({ digits: "1234" });
  assert.equal(await pending, null);
  assert.equal(holder.view, "words");
  assert.equal(holder.digits, null);
});

for (const [view, cancel] of [["vanishView", "vanishCancel"], ["claimView", "summonClose"]]) {
  test(`${cancel} discards pending digits`, async () => {
    const { promise, resolve } = Promise.withResolvers();
    const flow = createFlow({ prover: { request: () => promise } });
    const holder = { stage: "shown", key: "example", view: "words", digits: null };
    if (view === "vanishView") flow.state.vanish = holder;
    else flow.state.summon = { claim: holder };
    const pending = flow[view]("digits");
    flow[cancel]();
    resolve({ digits: "1234" });
    assert.equal(await pending, null);
    assert.equal(holder.view, "words");
    assert.equal(holder.digits, null);
  });
}

test("closing a summon discards a rejected digit request", async () => {
  const digits = Promise.withResolvers();
  const flow = createFlow({ prover: { request: () => digits.promise } });
  flow.state.summon = { claim: { stage: "shown", key: "example", view: "words" } };
  const pending = flow.claimView("digits");
  flow.summonClose();
  digits.reject(new Error("cancelled"));
  assert.equal(await pending, null);
});

test("only the latest digit request reports its failure", async () => {
  const older = Promise.withResolvers();
  const newer = Promise.withResolvers();
  const requests = [older, newer];
  const flow = createFlow({ prover: { request: () => requests.shift().promise } });
  flow.state.vanish = { stage: "shown", key: "example", view: "words" };
  const stale = flow.vanishView("digits");
  const current = flow.vanishView("digits");
  const failure = new Error("current failure");
  newer.reject(failure);
  await assert.rejects(current, (err) => err === failure);
  older.reject(new Error("late failure"));
  assert.equal(await stale, null);
});

test("a quiet root change reports the height after the checkpoint", async () => {
  const blocks = [100, 101].map((number) => ({ number, coinTreeRoot: new Uint8Array(32).fill(number) }));
  await assert.rejects(checkCoinBlockRoots(null, [{ count: 0 }], blocks, [0, 0], { startHeight: 100 }), /block 101 changed/);
});

test("a throwing storage getter leaves the header store unavailable", () => {
  const original = Object.getOwnPropertyDescriptor(globalThis, "indexedDB");
  Object.defineProperty(globalThis, "indexedDB", { configurable: true, get() { throw new Error("unavailable"); } });
  try {
    assert.equal(createHeaderStore(), null);
  } finally {
    if (original) Object.defineProperty(globalThis, "indexedDB", original);
    else delete globalThis.indexedDB;
  }
});

test("a bad second record aborts the first queued header write", async () => {
  const events = [];
  const tx = {
    objectStore: () => ({ put: () => events.push("put") }),
    abort: () => events.push("abort"),
  };
  const request = { result: { transaction: () => tx } };
  const store = createHeaderStore({ open: () => request });
  request.onsuccess();
  await assert.rejects(store.save("entry", [{ number: 1 }, { number: "bad" }]), SyntaxError);
  assert.deepEqual(events, ["put", "abort"]);
});

for (const method of ["focus", "postMessage"]) {
  test(`a popup ${method} failure rejects the connection`, async () => {
    const origin = "https://wallet.example";
    const popup = { [method]() { throw new Error("dispatch failed"); } };
    let deliver;
    const win = {
      open: () => popup,
      addEventListener: (_, listener) => { deliver = listener; },
      setInterval() {},
    };
    const answer = popupConnector({ win, origin }).connect();
    deliver({ origin, source: popup, data: { ready: true } });
    await assert.rejects(answer, /dispatch failed/);
  });
}

test("serialization errors leave all RPC endpoints alone", async () => {
  const calls = [];
  const rpc = createRpc("https://primary.example", {
    fallbacks: ["https://backup.example"],
    fetch: async (url) => calls.push(url),
  });
  await assert.rejects(rpc.call("example", [1n]), TypeError);
  assert.deepEqual(calls, []);
});

test("neither block sampler attempts a draw beyond the 32-bit range", () => {
  const random = () => assert.fail("unexpected draw");
  assert.throws(() => drawBlocks({ random, total: 2 ** 32 + 1, real: null }), /cannot draw/);
  const sets = createBlockSets({ random });
  assert.throws(() => sets.blocksFor("id", { first: 0, last: 2 ** 32, real: null }), /cannot draw/);
});

test("leaf inputs reject values that would wrap before reaching the module", () => {
  const ghost = new Ghost({});
  const args = { leaves: new Uint8Array(32), position: 0, number: 0n };
  assert.throws(() => ghost.prove({ ...args, position: 2 ** 32 }), /invalid coin position/);
  assert.throws(() => ghost.prove({ ...args, number: 2n ** 64n }), /invalid commitment number/);
});

test("a synchronous post failure clears the prover timer", async () => {
  const cleared = [];
  const prover = createProver({ listen() {}, post() { throw new Error("cannot clone"); } }, {
    setTimer: () => 1, clearTimer: (id) => cleared.push(id),
  });
  await assert.rejects(prover.request("example"), /cannot clone/);
  assert.deepEqual(cleared, [1]);
});

test("concurrent requests share a failed load and the next request retries", async () => {
  let loads = 0;
  const replies = [];
  const handle = createWorker(async () => {
    if (++loads === 1) throw new Error("load failed");
    return { checkKey: () => true };
  }, (reply) => replies.push(reply), (ghost) => ghost);
  const ask = (id) => handle({ id, op: "checkKey" });
  await Promise.all([ask(1), ask(2)]);
  assert.equal(loads, 1);
  assert.equal(replies.filter((r) => r.type === "error").length, 2);
  await ask(3);
  assert.equal(loads, 2);
  assert.deepEqual(replies.at(-1), { id: 3, type: "result", result: true });
});

for (const cause of ["error", "timeout"]) {
  test(`a browser worker is replaced on the next request after a worker ${cause}`, async (t) => {
    t.mock.timers.enable({ apis: ["setTimeout"] });
    const original = Object.getOwnPropertyDescriptor(globalThis, "Worker");
    const workers = [];
    globalThis.Worker = class {
      constructor() { workers.push(this); }
      postMessage(message) { this.message = message; }
      terminate() { this.stopped = true; }
    };
    const prover = browserProver();
    try {
      const pending = prover.request("example");
      const failed = workers[0];
      if (cause === "timeout") {
        t.mock.timers.tick(1);
        const other = prover.request("other");
        t.mock.timers.tick(WORKER_TIMEOUT_MS - 1);
        assert.equal(failed.stopped, true);
        await assert.rejects(pending, isWorkerTimeout);
        await assert.rejects(other, (err) => {
          assert.match(err.message, /worker stopped/);
          return isWorkerTimeout(err);
        });
      } else {
        failed.onerror({ message: "thread failed" });
        await assert.rejects(pending, /thread failed/);
      }
      assert.equal(workers.length, 1);
      assert.equal(failed.stopped, true);
      const retry = prover.request("example");
      assert.equal(workers.length, 2);
      failed.onerror({ message: "late error" });
      const fresh = workers[1];
      fresh.onmessage({ data: { id: fresh.message.id, type: "result", result: true } });
      assert.equal(await retry, true);
    } finally {
      prover.terminate();
      if (original) Object.defineProperty(globalThis, "Worker", original);
      else delete globalThis.Worker;
    }
  });
}

function syntheticGenesis() {
  const block = { hash: "0x" + "01".repeat(32) };
  for (const [name, kind, size] of HEADER_FIELDS) {
    block[name] = kind === "int" ? "0x0" : "0x" + "00".repeat(size);
  }
  return block;
}

for (const phase of ["loading an empty store", "adding saved headers"]) {
  test("a worker replaced while " + phase + " retains the rebuilt chain", async () => {
    const genesis = syntheticGenesis();
    const child = { ...genesis, number: "0x1", parentHash: genesis.hash, hash: "0x" + "02".repeat(32) };
    const hash = new Uint8Array(32).fill(2);
    const starts = [];
    const prover = {
      generation: 0,
      async request(op) {
        if (op === "chainStart") {
          starts.push(this.generation);
          return { startHash: new Uint8Array(32).fill(1) };
        }
        if (op === "chainAddSaved") {
          this.generation++;
          throw new Error("the worker did not answer in time");
        }
        if (op === "chainAdd") return { adopted: 1, removed: 0n, best: { hash } };
        assert.equal(op, "chainView");
        return { best: { hash }, confirmations: 1n, hashes: [hash] };
      },
    };
    let saved = [child];
    const headerStore = {
      async load() {
        if (phase === "loading an empty store") {
          prover.generation++;
          return [];
        }
        return saved;
      },
      clear: () => { saved = []; },
      save() {},
    };
    const flow = createFlow({
      prover, headerStore, fetch: fixtureEndpoint([genesis, child]), networks: { [CHAIN_ID]: { genesisHash: genesis.hash } },
    });
    flow.state.vanish = {
      stage: "done", commitment: new Uint8Array(32), chainId: BigInt(CHAIN_ID), block: 1, blockHash: hash,
    };
    assert.equal((await flow.vanishRecheck()).stage, "done");
    assert.equal((await flow.vanishRecheck()).stage, "done");
    assert.deepEqual(starts, [0, 1]);
  });
}

test("retry starts the header chain again after an initialized worker times out", async (t) => {
  t.mock.timers.enable({ apis: ["setTimeout"] });
  const hash = new Uint8Array(32).fill(1);
  const block = syntheticGenesis();
  const original = Object.getOwnPropertyDescriptor(globalThis, "Worker");
  const workers = [];
  globalThis.Worker = class {
    constructor() { workers.push(this); }
    postMessage({ id, op }) {
      if (op === "chainStart") {
        assert.ok(!this.started, "reuse the chain while the worker is healthy");
        this.started = true;
      } else {
        assert.equal(op, "chainView");
        assert.ok(this.started, "chainView requires chainStart on this worker");
        if (this === workers[0]) {
          t.mock.timers.tick(WORKER_TIMEOUT_MS);
          return;
        }
      }
      const result = op === "chainStart" ? { startHash: hash } : { best: { hash }, confirmations: 1n, hashes: [hash] };
      this.onmessage({ data: { id, type: "result", result } });
    }
    terminate() {}
  };
  const prover = browserProver();
  try {
    const flow = createFlow({
      prover, fetch: fixtureEndpoint([block]), networks: { [CHAIN_ID]: { genesisHash: block.hash } },
    });
    flow.state.vanish = {
      stage: "done", commitment: new Uint8Array(32), chainId: BigInt(CHAIN_ID), block: 0, blockHash: hash,
    };
    await assert.rejects(flow.vanishRecheck(), isWorkerTimeout);
    assert.equal(flow.state.chainRefused, null);
    assert.equal((await flow.vanishRecheck()).stage, "done");
    assert.equal((await flow.vanishRecheck()).stage, "done", "a subsequent check reuses the replacement chain");
    assert.equal(workers.length, 2);
  } finally {
    prover.terminate();
    if (original) Object.defineProperty(globalThis, "Worker", original);
    else delete globalThis.Worker;
  }
});

test("thread errors reject startup or surface to the worker after running", async (t) => {
  const worker = { postMessage: () => reply("ready") };
  const reply = (op) => worker.onmessage({ data: { op, message: "thread failed" } });
  worker.terminate = () => {};
  t.mock.method(WebAssembly, "compile", async () => ({}));
  t.mock.method(WebAssembly, "instantiate", async () => ({ exports: {
    __tls_size: { value: 16 }, __tls_align: { value: 16 },
    ghost_thread_memory: () => 16,
    ghost_threads_start() { reply("running"); return 0; },
  } }));
  await loadThreadedExports(null, 2, () => worker);
  assert.throws(() => reply("error"), /thread failed/);
  worker.postMessage = () => reply("error");
  await assert.rejects(loadThreadedExports(null, 2, () => worker), /thread failed/);
});

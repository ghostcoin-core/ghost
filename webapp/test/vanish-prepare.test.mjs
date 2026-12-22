// The first few blocks in the recorded public chain, checked by the
// actual web worker. Both public sources and the wallet are local doubles.
// Declining the approval prompt guarantees there is no signed transaction.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { ChainRefused, createFlow } from "../src/flow.mjs";
import { NETWORKS } from "../src/header.mjs";
import { PUBLIC_CHAIN_ID, PUBLIC_ENDPOINTS } from "../src/rpc.mjs";
import { buildModuleIfMissing, nodeProver, wasmPath } from "./support/env.mjs";

buildModuleIfMissing(wasmPath);
const blocks = JSON.parse(readFileSync(new URL("./fixtures/public-testnet-headers.json", import.meta.url)));
const pin = {
  height: 1, hash: blocks[1].hash, keyBlocks: [[0, blocks[0].hash]],
  totalWork: String(BigInt(blocks[0].difficulty) + BigInt(blocks[1].difficulty)),
};
const id = "0x" + PUBLIC_CHAIN_ID.toString(16);
const declined = { name: "WalletRejected" };

async function page(t, options = {}) {
  const network = { ...NETWORKS[PUBLIC_CHAIN_ID], pin: options.noPin ? null : pin };
  const view = {
    head: 4, age: 60, prompts: 0, writes: [], reads: [], ops: [], seals: [], sent: 0,
  };
  const prover = nodeProver();
  t.after(() => prover.terminate());
  const request = prover.request.bind(prover);
  prover.request = async (op, args) => {
    view.ops.push(op);
    if (op === "chainAdd") {
      view.seals.push(args.headers.length);
      if (view.refuse) return { adopted: 0, refused: { why: "check" } };
      if (view.sealGate) {
        const gate = view.sealGate;
        view.sealGate = null;
        gate.start.resolve();
        await gate.resume.promise;
      }
    }
    return request(op, args);
  };
  const fetch = async (url, init) => {
    const peer = PUBLIC_ENDPOINTS.indexOf(url);
    const payload = JSON.parse(init.body);
    const answer = ({ method, params, id: rpcId }) => {
      view.reads.push({ peer, method, params });
      let result;
      if (method === "eth_chainId") result = peer === 1 && view.wrongChain ? "0x1" : id;
      else if (method === "eth_blockNumber") result = "0x" + view.head.toString(16);
      else if (method === "eth_getBlockByNumber") {
        const height = params[0] === "latest" ? view.head : Number(BigInt(params[0]));
        result = blocks[height] ?? null;
        if (view.conflict && peer === 1) result = { ...result, hash: blocks[0].hash };
      } else if (method === "eth_getBalance") result = "0x" + (10n ** 20n).toString(16);
      else if (method === "eth_getTransactionCount") result = "0x0";
      else if (method === "eth_maxPriorityFeePerGas") result = "0x1";
      else if (method === "eth_estimateGas") result = "0x38000";
      else {
        if (method === "eth_sendRawTransaction") view.sent++;
        throw new Error("unexpected RPC");
      }
      return { jsonrpc: "2.0", id: rpcId, result };
    };
    if (peer === 1 && view.unavailable) throw new Error("offline");
    const reply = Array.isArray(payload) ? payload.map(answer) : answer(payload);
    if (view.readGate && (view.waitForId ? payload.method === "eth_chainId" : payload.params?.[0] === "0x1")) {
      const gate = view.readGate;
      view.readGate = null;
      gate.start.resolve(init.signal);
      await gate.resume.promise;
    }
    return new Response(JSON.stringify(reply), { headers: { "content-type": "application/json" } });
  };
  const flow = createFlow({
    endpoint: PUBLIC_ENDPOINTS[0], networks: { [PUBLIC_CHAIN_ID]: network }, prover, fetch,
    clock: () => Number(BigInt(blocks[view.head].timestamp)) + view.age,
    headerStore: {
      load: async () => options.cached ?? [],
      save: async (_, records) => view.writes.push(records.length),
      clear: async () => view.writes.push("clear"),
    },
  });
  assert.equal(flow.prepareVanishHeaders(), undefined);
  const wallet = {
    connect: async () => ({ address: "0x" + "1".repeat(40) }),
    signTransaction: async () => {
      view.prompts++;
      throw Object.assign(new Error("declined"), { code: 4001 });
    },
  };
  await flow.walletConnect(wallet);
  assert.equal(flow.prepareVanishHeaders(), undefined);
  const key = await flow.vanishStart("1");
  view.reads.length = view.ops.length = 0;
  const answers = () => flow.vanishSaved().map((n) => key.split(" ")[n - 1]);
  t.after(() => assert.equal(view.sent, 0));
  return { flow, view, answers, wallet };
}

function gate() {
  return { start: Promise.withResolvers(), resume: Promise.withResolvers() };
}

test("key backup checks only public headers once, without producing a confirmation or asking the wallet", async (t) => {
  const { flow, view, answers } = await page(t);
  const work = flow.prepareVanishHeaders();
  assert.equal(flow.prepareVanishHeaders(), work);
  await work;
  assert.equal(flow.state.busy, null);
  assert.equal(flow.state.progress, null);
  assert.equal(flow.state.vanish.stage, "shown");
  assert.equal(view.prompts, 0);
  assert.deepEqual(view.writes, []);
  assert.deepEqual(view.ops, ["chainStart", "chainAdd", "chainAdd", "chainAdd"]);
  for (const { peer, method, params } of view.reads) {
    assert.ok(peer === 0 || peer === 1);
    if (method === "eth_getBlockByNumber") {
      assert.ok(blocks.slice(1, 5).some((block) => block.number === params[0]));
      assert.deepEqual(params, [params[0], false]);
    } else {
      assert.ok(method === "eth_chainId" || method === "eth_blockNumber");
      assert.deepEqual(params, []);
    }
  }
  view.reads.length = 0;
  const solution = answers();
  assert.equal((await flow.vanishCheck(["", "", ""])).ok, false);
  assert.equal(view.prompts, 0);
  assert.deepEqual(view.reads, []);
  view.head = 5;
  await assert.rejects(flow.vanishCheck(solution), declined);
  assert.equal(view.prompts, 1);
  assert.deepEqual(view.seals, [1, 1, 1, 1]);
  assert.deepEqual(view.writes, [4]);
  for (const peer of [0, 1]) {
    assert.ok(view.reads.some((r) => r.peer === peer && r.method === "eth_chainId"));
    assert.ok(view.reads.some((r) => r.peer === peer && r.params[0] === "latest"));
  }
  assert.ok(!view.reads.some((r) => r.method === "eth_getBlockByNumber" && ["0x2", "0x3"].includes(r.params[0])));
});

test("a prepared tip never authorizes a stale, rolled back, unavailable or conflicting head", async (t) => {
  const { flow, view, answers } = await page(t);
  await flow.prepareVanishHeaders();
  const solution = answers();
  for (const [name, value] of [["head", 3], ["age", 500], ["unavailable", true], ["conflict", true], ["wrongChain", true]]) {
    const saved = view[name];
    view[name] = value;
    await assert.rejects(flow.vanishCheck(solution), name === "head" ? /behind the checked chain/ : ChainRefused);
    view[name] = saved;
    assert.equal(view.prompts, 0);
    assert.ok(!view.ops.includes("commit"));
    assert.deepEqual(view.writes, []);
  }
  await assert.rejects(flow.vanishCheck(solution), declined);
  assert.equal(view.prompts, 1);
  assert.deepEqual(view.seals, [1, 1, 1]);
  assert.deepEqual(view.writes, [3]);
  assert.equal(flow.state.chainRefused, null);
});

test("a refused preparation has no side effects and leaves the full check to the foreground", async (t) => {
  const { flow, view, answers } = await page(t);
  view.refuse = true;
  await flow.prepareVanishHeaders();
  assert.deepEqual(view.seals, [1]);
  assert.deepEqual(view.writes, []);
  assert.equal(flow.state.chainRefused, null);
  assert.equal(flow.state.error, null);
  view.refuse = false;
  await assert.rejects(flow.vanishCheck(answers()), declined);
  assert.deepEqual(view.seals, [1, 3]);
  assert.equal(view.ops.filter((op) => op === "chainStart").length, 2);
  assert.equal(view.prompts, 1);
});

test("approval takes over after a single in-flight seal and checks the rest", async (t) => {
  const { flow, view, answers } = await page(t);
  const pending = (view.sealGate = gate());
  const work = flow.prepareVanishHeaders();
  await pending.start.promise;
  const approval = flow.vanishCheck(answers());
  await new Promise(setImmediate);
  assert.equal(view.prompts, 0);
  pending.resume.resolve();
  await work;
  await assert.rejects(approval, declined);
  assert.deepEqual(view.seals, [1, 2]);
  assert.equal(view.prompts, 1);
  assert.deepEqual(view.writes, [3]);
});

test("cancel during handover drops the work even if the worker has not yet answered", async (t) => {
  const { flow, view, answers } = await page(t);
  const pending = (view.sealGate = gate());
  const work = flow.prepareVanishHeaders();
  await pending.start.promise;
  const approval = flow.vanishCheck(answers());
  await new Promise(setImmediate);
  flow.vanishCancel();
  await assert.rejects(approval, /cancelled or changed/);
  pending.resume.resolve();
  await work;
  assert.deepEqual(view.seals, [1]);
  assert.deepEqual(view.writes, []);
  assert.equal(view.prompts, 0);
  assert.ok(!view.ops.includes("commit"));
});

test("leaving or replacing the key, wallet, destination or node aborts public reads", async (t) => {
  const { flow, view, wallet } = await page(t);
  for (const leave of [
    () => flow.vanishStart("2"),
    () => flow.setCommitEntry("0x" + "3".repeat(40)),
    () => flow.setEndpoint(PUBLIC_ENDPOINTS[1]),
    () => flow.walletConnect(wallet),
    () => flow.walletDisconnect(),
    () => flow.vanishCancel(),
  ]) {
    const pending = (view.readGate = gate());
    const work = flow.prepareVanishHeaders();
    const signal = await pending.start.promise;
    await leave();
    assert.ok(signal.aborted);
    pending.resume.resolve();
    await work;
    if (!flow.state.wallet) await flow.walletConnect(wallet);
  }
  assert.equal(view.prompts, 0);
  assert.deepEqual(view.writes, []);
  assert.ok(!view.ops.includes("chainStart"));
});

test("preparation skips custom nodes, absent checkpoints, existing caches and excessive gaps", async (t) => {
  for (const settings of [{ noPin: true }, { cached: [blocks[2]] }, { local: true }]) {
    const { flow, view } = await page(t, settings);
    if (settings.local) flow.setEndpoint("http://127.0.0.1:8545");
    await flow.prepareVanishHeaders();
    assert.deepEqual(view.reads, []);
    assert.deepEqual(view.ops, []);
  }
  const { flow, view } = await page(t);
  view.head = 1025;
  await flow.prepareVanishHeaders();
  assert.ok(!view.reads.some((r) => r.method === "eth_getBlockByNumber"));
  await flow.vanishStart("1");
  view.head = 900;
  await flow.prepareVanishHeaders();
  // The stand-in has no block 65. Even a large gap asks only to the cap.
  assert.deepEqual(view.reads.filter((r) => r.method === "eth_getBlockByNumber").map((r) => r.params[0]), ["0x41", "0x41"]);
  assert.ok(!view.ops.includes("chainStart"));
  assert.equal(view.prompts, 0);
});

test("approval does not wait for speculative downloads and ignores their late replies", async (t) => {
  const { flow, view, answers } = await page(t);
  const pending = (view.readGate = gate());
  const work = flow.prepareVanishHeaders();
  const signal = await pending.start.promise;
  await assert.rejects(flow.vanishCheck(answers()), declined);
  assert.ok(signal.aborted);
  pending.resume.resolve();
  await work;
  assert.equal(view.ops.filter((op) => op === "chainStart").length, 1);
  assert.deepEqual(view.seals, [3]);
  assert.equal(view.prompts, 1);
  assert.deepEqual(view.writes, [3]);
});

test("a cancellation during the fresh network check never resumes prepared work", async (t) => {
  const { flow, view, answers } = await page(t);
  await flow.prepareVanishHeaders();
  const pending = (view.readGate = gate());
  view.waitForId = true;
  const approval = flow.vanishCheck(answers());
  await pending.start.promise;
  flow.vanishCancel();
  pending.resume.resolve();
  await assert.rejects(approval, /cancelled or changed/);
  assert.deepEqual(view.ops, ["chainStart", "chainAdd", "chainAdd", "chainAdd"]);
  assert.deepEqual(view.writes, []);
  assert.equal(view.prompts, 0);
});

test("speculative source failures leave no error or chain and a retry checks every seal", async (t) => {
  const { flow, view } = await page(t);
  for (const failure of ["wrongChain", "conflict", "unavailable"]) {
    view[failure] = true;
    await flow.prepareVanishHeaders();
    view[failure] = false;
    assert.equal(flow.state.error, null);
    assert.equal(flow.state.chainRefused, null);
    assert.ok(!view.ops.includes("chainStart"));
    assert.deepEqual(view.writes, []);
    flow.vanishCancel();
    await flow.vanishStart("1");
  }
  await flow.prepareVanishHeaders();
  assert.deepEqual(view.seals, [1, 1, 1]);
  assert.equal(view.prompts, 0);
});

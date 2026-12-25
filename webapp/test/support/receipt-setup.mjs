import assert from "node:assert/strict";

import { toHex } from "../../src/bytes.mjs";
import { DEFAULT_COMMIT_ENTRY, createFlow } from "../../src/flow.mjs";
import { loadModule, nodeProver, openTestWallet } from "./env.mjs";
import { startFakeNode } from "./fake-node.mjs";
import { answersFor } from "./flow-setup.mjs";

// A flow with its own worker on `node`, recording the worker's requests.
export function freshFlow(node) {
  const worker = nodeProver();
  const ops = [];
  const prover = {
    request(op, args, onProgress) {
      ops.push(op);
      return worker.request(op, args, onProgress);
    },
  };
  const flow = createFlow({
    prover,
    endpoint: node.url,
    networks: node.networks(),
    pollMs: 5,
    maxPolls: 20,
    sleep: async () => node.mine(),
  });
  return { flow, ops, close: () => worker.terminate() };
}

// A stand-in whose tree holds strangers' coins around the key's coin, and
// the key; `position` is the key's leaf.
export async function chainWithCoin() {
  const ghost = await loadModule();
  const node = await startFakeNode({ ghost, commitEntry: DEFAULT_COMMIT_ENTRY });
  let page;
  try {
    node.foreignCommits(2);
    page = freshFlow(node);
    const { flow } = page;
    await openTestWallet(flow, node);
    const key = await flow.vanishStart("1");
    assert.equal((await flow.vanishCheck(answersFor(key, flow.vanishSaved()))).ok, true);
    const position = node.leaves.findIndex((l) => toHex(l.commitment) === toHex(node.commits[0].commitment));
    node.foreignCommits(2);
    node.mineTo(node.tip() + 3);
    return { ghost, node, key, position };
  } catch (error) {
    await node.close();
    throw error;
  } finally {
    page?.close();
  }
}

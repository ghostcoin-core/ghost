import assert from "node:assert/strict";
import test from "node:test";

import { toHex, word } from "../src/bytes.mjs";
import { rlpString } from "../src/header.mjs";
import { cleanUp } from "./support/cleanup.mjs";
import { stateOf, trie } from "./support/coin-state.mjs";
import { sha256 } from "./support/fake-node.mjs";
import { flowOn } from "./support/moving-node.mjs";

test("the fixture trie rejects duplicate paths even below a branch", () => {
  const entry = [word(1), word(2)];
  assert.throws(() => trie(sha256, [entry, [word(3), word(4)], entry]), /duplicate trie path/);
});

test("a zero commitment leaves only the count in storage", () => {
  const address = toHex(new Uint8Array(20));
  const { proof } = stateOf({ keccak256: sha256 }, address, [{ commitment: word(0) }]);
  const countOnly = trie(sha256, [[word(1), rlpString(Uint8Array.of(1))]]);
  assert.equal(proof.storageProof[4].value, toHex(word(0)));
  assert.deepEqual(proof.storageProof[4].proof, countOnly.proof(word(4)));
});

test("cleanup still stops the node after a pacer failure", async () => {
  const calls = [];
  await assert.rejects(cleanUp([
    async () => { calls.push("pacer"); throw new Error("stop failed"); },
    () => calls.push("node"),
  ]), /stop failed/);
  assert.deepEqual(calls, ["pacer", "node"]);
});

test("the moving flow forwards changes while recording stages", () => {
  const changes = [];
  const { flow, stages } = flowOn({}, { onChange: (s) => changes.push(s) });
  flow.state.progress = { stage: "checking" };
  flow.summonClose();
  assert.deepEqual(changes, [flow.state]);
  assert.deepEqual(stages, ["checking"]);
});

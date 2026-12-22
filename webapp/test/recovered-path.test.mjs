// A full production-depth tree whose last leaf is the coin. Every sibling
// subtree is filled with copies of one fixture leaf. Compute those roots
// locally in 32 steps without allocating four billion leaves.
import assert from "node:assert/strict";
import test from "node:test";

import { concat, equalBytes } from "../src/bytes.mjs";
import { keccak256 } from "../src/flow.mjs";
import { buildModuleIfMissing, loadModule, nodeProver, wasmPath } from "./support/env.mjs";

buildModuleIfMissing(wasmPath);
const ghost = await loadModule();
const random = () => crypto.getRandomValues(new Uint8Array(32));
const tag = new TextEncoder().encode("ghost/coin-tree-node/v1");
const node = (level, left, right) => keccak256(concat([Uint8Array.of(tag.length), tag, Uint8Array.of(level), left, right]));

function fixture() {
  const key = ghost.newKey(random());
  const chainId = 7n;
  const amount = 10n ** 18n;
  const coin = ghost.commit({ chainId, key, amount, seed: random() });
  const path = new Uint8Array(32 * 32);
  let root = coin.commitment;
  let sibling = new Uint8Array(32).fill(0x43);
  for (let level = 0; level < 32; level++) {
    path.set(sibling, 32 * level);
    root = node(level, sibling, root);
    sibling = node(level, sibling, sibling);
  }
  const args = {
    chainId, domain: new Uint8Array(32), key, kind: "partial", number: 0n, amount, salt: coin.payload.slice(34, 50),
    recipient: new Uint8Array(20).fill(1), out: 7n, fee: 1n, root, path, position: 0xffffffff,
  };
  return { args, coin };
}

function check(args, result, coin) {
  const { chainId, domain } = args;
  const got = ghost.decodeEnvelope({ chainId, domain, envelope: result.envelope });
  assert.ok(equalBytes(got.root, args.root));
  assert.ok(equalBytes(got.marker, coin.marker));
  assert.ok(equalBytes(got.recipient, args.recipient));
  assert.ok(equalBytes(got.remainder, result.remainder.commitment));
  assert.equal(got.out, args.out);
  assert.equal(got.fee, args.fee);
  assert.equal(result.remainder.amount, args.amount - args.out - args.fee);
}

test("the worker proves and verifies a recovered path at the last position of a full coin tree", async (t) => {
  const prover = nodeProver();
  t.after(() => prover.terminate());
  const { args, coin } = fixture();
  const result = await prover.request("prove", args);
  check(args, result, coin);
  assert.equal(result.remainder.number, 1n);
  assert.equal(Object.hasOwn(result, "path"), false);
});

test("only the correct path, position and root can prove the recovered coin", () => {
  const { args } = fixture();
  const path = args.path.slice();
  path[1023] ^= 1;
  const root = args.root.slice();
  root[0] ^= 1;
  for (const change of [{ path }, { position: 0x7fffffff }, { root }]) {
    // Refused membership follows the ordinary decoy proof path.
    assert.throws(() => ghost.prove({ ...args, ...change, seed: random(), zk: random() }), /coin is not in the tree under the chosen root/);
  }
});

test("a prepared path has exactly 32 siblings and cannot be mixed with leaves or truncated indices", () => {
  const { args } = fixture();
  for (const path of [null, args.path.subarray(1), new Uint8Array(1025), new Uint16Array(1024), [...args.path]]) {
    assert.throws(() => ghost.prove({ ...args, path }), /32 sibling hashes/);
  }
  assert.throws(() => ghost.prove({ ...args, leaves: new Uint8Array(0) }), /either leaves or a coin path/);
  for (const position of [-1, 0.5, 0x100000000, 0x1ffffffff]) {
    assert.throws(() => ghost.prove({ ...args, position }), /invalid coin position/);
  }
  for (const number of [-1n, 1n << 64n, 2 ** 53]) {
    assert.throws(() => ghost.prove({ ...args, number }), /invalid commitment number/);
  }
  assert.throws(() => ghost.prove({ ...args, salt: null, seed: random(), zk: random() }), /without a salt/);
});

test("the original leaf input still proves a coin from position zero", () => {
  const { args: { path, ...base }, coin } = fixture();
  const leaves = coin.commitment;
  const { root } = ghost.treeRoots(leaves);
  const args = { ...base, position: 0, leaves, root, seed: random(), zk: random() };
  check(args, ghost.prove(args), coin);
});

test("a claim with a recovered path starts a fresh coin and a decoy uses a throwaway coin", () => {
  const { args, coin } = fixture();
  const claim = {
    ...args, kind: "claim", newKey: ghost.newKey(random()), recipient: new Uint8Array(20), out: 0n,
    seed: random(), zk: random(),
  };
  const result = ghost.prove(claim);
  check(claim, result, coin);
  assert.equal(result.remainder.number, 0n);

  // The decoy must also work at the last position without any real key.
  const decoy = ghost.prove({ ...claim, decoy: true, key: "", newKey: "", seed: random(), zk: random() });
  const { chainId, domain } = args;
  const checked = ghost.decodeEnvelope({ chainId, domain, envelope: decoy.envelope });
  assert.ok(!equalBytes(checked.root, args.root));
  assert.ok(!equalBytes(checked.marker, coin.marker));
});

// Exercise the user-facing checks offline. Test labels are dummy strings.
import assert from "node:assert/strict";
import {
  pickGroups, wrongWords, SAVE_CHECK_GROUPS, KEY_WORDS, keyStatus, TREE_DEPTH, ZERO_ADDRESS,
} from "../../../webapp/src/flow.mjs";
import { fromHex } from "../../../webapp/src/bytes.mjs";
import { formatGhost } from "../../../webapp/src/chain.mjs";

assert.equal(KEY_WORDS, 24);
assert.equal(SAVE_CHECK_GROUPS, 3);
const labels = Array.from({ length: KEY_WORDS }, (_, i) => "token-" + (i + 1));
const words = labels.join("  \n");
let triples = 0;
const counts = new Array(KEY_WORDS).fill(0);
for (let a = 1; a <= 22; a++) {
  for (let b = a + 1; b <= 23; b++) {
    for (let c = b + 1; c <= 24; c++) {
      const expected = [a, b, c];
      let calls = 0;
      const groups = pickGroups(() => {
        assert.equal(++calls, 1);
        return Uint8Array.of(255, 240, c - 1, c - 1, b - 1, a - 1);
      });
      assert.deepEqual(groups, expected);
      for (const i of groups) counts[i - 1]++;
      for (let mask = 0; mask < 8; mask++) {
        const bad = (_, i) => (mask & (1 << i)) !== 0;
        const typed = expected.map((p, i) => bad(p, i) ? labels[p - 1] + "x" :
          " " + labels[p - 1].toUpperCase() + " ");
        assert.deepEqual(wrongWords(words, groups, typed), expected.filter(bad));
      }
      assert.deepEqual(wrongWords(words, groups, []), expected);
      triples++;
    }
  }
}
assert.equal(triples, 2024);
assert.ok(counts.every(n => n === 253));
console.log("Compared all 2024 triples and 16192 answer patterns");

const treeDepth = TREE_DEPTH;
const progress = () => {};
const prover = {};
const planReveal = async (_, scan) => ({ fee: scan.fee });
// INSERT REVEAL

for (const amount of [0n, 1n, 100n, (1n << 96n) - 1n]) {
  for (const fee of [0n, 1n, amount, amount + 1n]) {
    const coin = { number: 12n, position: 2, treeIndex: 0, amount, spent: false };
    const scan = { found: [coin], chain: { chainId: 9n }, fee };
    const args = { kind: "claim", key: "before", newKey: "after", out: 99n };
    if (fee > amount) {
      await assert.rejects(revealArgs(scan, args), /with the fee/);
    } else {
      const result = await revealArgs(scan, args);
      assert.equal(result.out, 0n);
      assert.equal(result.fee, fee);
      assert.deepEqual(result.recipient, new Uint8Array(20));
      assert.equal(result.newKey, "after");
      assert.equal(result.key, "before");
    }
  }
}
console.log("Checked 16 browser claim argument cases");

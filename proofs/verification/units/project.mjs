// Capture the input writers before any signing, proving or network work.
import assert from "node:assert/strict";
import { writeFileSync } from "node:fs";
import { join } from "node:path";
import { DECIMALS, V_MAX, parseGhost, formatGhost } from "../../../webapp/src/chain.mjs";
import { COMMIT_DATA_BYTES, COMMIT_DATA_VERSION } from "../../../webapp/src/flow.mjs";
import { word, fromWord } from "../../../webapp/src/bytes.mjs";
import { Ghost } from "../../../webapp/src/wasm.mjs";

const work = process.argv[2];
const scale = 10n ** BigInt(DECIMALS);
writeFileSync(join(work, "UnitsConfig.lean"), `-- Projected from the browser and checked against the client value type.
namespace Ghost.Units

def decimals : Nat := ${DECIMALS}
def scale : Nat := ${scale}
def maximum : Nat := ${V_MAX}

end Ghost.Units
`);

const rows = [
  0n, 1n, 9n, 10n, 255n, 256n, 257n, 65535n, 65536n, scale / 10n, scale - 1n, scale,
  scale + 1n, 5n * scale / 4n, 1n << 64n, 1n << 95n, V_MAX - 1n, V_MAX,
];
const cases = new Set(rows);
for (const [radix, count] of [[2n, 95], [10n, 28]]) {
  for (let i = 1; i <= count; i++) {
    for (const offset of [-1n, 0n, 1n]) cases.add(radix ** BigInt(i) + offset);
  }
}
const digits = text => "[" + [...text].join(",") + "]";
const example = n => {
  const [whole, frac = ""] = formatGhost(n).split(".");
  return "  (" + n + ",⟨" + digits(whole) + "," + digits(frac) + "⟩,[" + [...word(n)].join(",") + "])";
};
writeFileSync(join(work, "UnitRows.lean"), `-- Captured from the decimal formatter and the browser word writer.
import Decimal

namespace Ghost.Units

def examples : List (Nat × Parts × List Nat) := [
${rows.map(example).join(",\n")}]

end Ghost.Units
`);

const bytes = (n, b = 0) => new Uint8Array(n).fill(b);
const packets = [];
const writer = new Ghost(null);
let entry;
writer.call = (name, input) => {
  assert.equal(name, entry);
  packets.push(Buffer.from(input));
  return bytes(136);
};
const chainId = 91n;
const data = bytes(COMMIT_DATA_BYTES, 9);
data.set(COMMIT_DATA_VERSION);
let idx = 0;
for (const n of cases) {
  const text = formatGhost(n);
  const amount = parseGhost(text);
  assert.equal(amount, n);
  assert.equal(parseGhost("  000" + text + "  "), n);
  assert.equal(fromWord(word(n)), n);
  packets.push(Buffer.from(word(n)));
  entry = "ghost_commit";
  writer.commit({ chainId, amount, seed: bytes(32), key: "" });
  entry = "ghost_prove";
  writer.prove({
    chainId, domain: bytes(32, 8), root: bytes(32, 2), recipient: bytes(20, 3), kind: "partial",
    out: amount, fee: 17n, number: 0n, amount: V_MAX, position: 0, leaves: bytes(32), salt: bytes(16),
    seed: bytes(32), zk: bytes(32), key: "",
  });
  entry = "ghost_verify_commit_payment";
  writer.verifyCommitPayment({
    fields: {
      chainId, genesis: bytes(32, 4), nonce: BigInt(idx++), gasLimit: 123456n, maxPriorityFeePerGas: 7n,
      maxFeePerGas: 17n, to: bytes(20, 5), value: amount, data,
    },
    sender: bytes(20, 6), envelope: bytes(1, 42),
  });
}
for (const value of [V_MAX + 1n, 1n << 128n, 1n << 255n, (1n << 256n) - 1n]) {
  packets.push(Buffer.from(word(value)));
}
for (const text of ["", ".", ".2", "1.", "+1", "-1", "1e4", "1,000", "1 2", "0.0000000000000000001", formatGhost(V_MAX + 1n)]) {
  assert.throws(() => parseGhost(text));
}
assert.throws(() => word(-1n));
assert.throws(() => word(1n << 256n));
writeFileSync(join(work, "inputs.bin"), Buffer.concat(packets));
writeFileSync(join(work, "cases.txt"), [...cases].join("\n") + "\n");
console.log(`Checked ${cases.size} distinct amounts at binary and decimal boundaries.`);

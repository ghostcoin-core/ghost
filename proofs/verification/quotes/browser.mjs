import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import {
  G_PRIV, FEE_WINDOW, FEE_STEPS, TIP_DIVISOR, MIN_VANISH_FEES,
  V_MAX, nextBaseFee, feeForNextBlock, feeStillAccepted, windowStart, minVanishFor, feeForPrice, windowPrice,
} from "../../../webapp/src/chain.mjs";

assert.equal(G_PRIV, 26614792n);
assert.equal(FEE_WINDOW, 4);
assert.equal(FEE_STEPS, 1);
assert.equal(TIP_DIVISOR, 10n);
assert.equal(MIN_VANISH_FEES, 4n);
let checked = 0;
for (const line of readFileSync(process.argv[2], "utf8").trim().split("\n")) {
  const parts = line.split(" ");
  const [height, gasLimit, gasUsed, baseFee, child, current, previous, gas, quote, paid] =
    parts.slice(0, 10).map(BigInt);
  if (gas !== G_PRIV) continue; // The page quotes coins only.
  const n = Number(height);
  assert(Number.isSafeInteger(n + 4));
  assert(paid <= V_MAX);
  const tip = { number: n - 1, gasLimit, gasUsed, baseFee };
  const start = windowStart(n);
  let reads = 0;
  const headerAt = async i => {
    ++reads;
    assert(0 <= i && i <= tip.number && n - i <= 7);
    assert(i === start || i === start - FEE_WINDOW);
    if (i === tip.number) assert.equal(current, baseFee);
    return { baseFee: i === start ? current : previous };
  };
  assert.equal(nextBaseFee(tip), child);
  const next = await feeForNextBlock(tip, headerAt);
  assert.equal(next.fee, quote);
  assert.equal(next.coverLimit, quote / gas);
  assert.equal(next.remaining, 4 - n % 4);
  assert.equal(next.wait, next.remaining < 2 || child * gas > quote);
  assert.equal(minVanishFor(tip), 4n * feeForPrice(windowPrice(child)).fee);
  assert(reads <= 1);
  reads = 0;
  assert.equal(await feeStillAccepted(paid, tip, headerAt), parts[10] === "true");
  assert(reads <= 2);
  checked++;
}
assert.equal(checked, 2457);
console.log(`Matched ${checked} browser decisions against the selected node.`);

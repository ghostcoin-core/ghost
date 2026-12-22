// Run the production outer loop against local deterministic callbacks.
// Each number is an opaque proof ID. No proof service or network is used.
import assert from "node:assert/strict";
import { writeFileSync } from "node:fs";
import {
  ChainRefused, keyStatus, HEAD_MOVED, WINDOW_FEE_REFUSED, HEAD_MOVED_PROOFS, HEAD_MOVED_MS, HEAD_MOVED_SENDS,
  STALE_ROOT_DEPTH, CHECKPOINT_WINDOW, isHeadMoved, isWindowFeeRefused, TREE_DEPTH, ZERO_ADDRESS,
} from "./flow.mjs";
import { SERVER_ERROR } from "./rpc.mjs";
import { equalBytes, toHex, fromHex } from "./bytes.mjs";
import { nextBaseFee, formatGhost } from "./chain.mjs";

// FEE CONSTANT

const knobs = [
  ["feeLimit", FEE_ATTEMPTS], ["movementLimit", HEAD_MOVED_PROOFS],
  ["sendsPerProof", HEAD_MOVED_SENDS], ["movingMillis", HEAD_MOVED_MS],
  ["maxRootAge", STALE_ROOT_DEPTH], ["checkpointSpan", CHECKPOINT_WINDOW],
];
writeFileSync("RetryLimits.lean", `-- Checked against the production defaults in the browser.
namespace Ghost.Retry

${knobs.map(([key, value]) => "def " + key + " : Nat := " + value).join("\n")}

end Ghost.Retry
`);

const schedules = [
  ["success", "Y", [0]],
  ["lateSuccess", "MMMMY", [0,0,0,0,0]],
  ["newProof", "MMMMMY", [0,0,0,0,0,1]],
  ["twoFees", "FFY", [0,1,2]],
  ["lastFee", "FFFY", [0,1,2]],
  ["lost", "EY", [0]],
  ["wrong", "XY", [0]],
  ["released", "LY", [0,0]],
  ["oldPin", "Y", []],
  ["expired", "Y", [1]],
  ["lateFee", "MY", [0,1]],
  ["stale", "MY", [0,1]],
  ["atDepth", "MY", [0,0]],
  ["timeout", "MY", [0]],
  ["tooMuch", "Y", []],
  ["otherTree", "FY", [0]],
  ["otherIndex", "FY", [0]],
  ["otherNumber", "FY", [0]],
  ["otherAmount", "FY", [0]],
  ["spent", "FY", [0]],
  ["change", "FY", [0]],
];

async function trial(label, schedule, expected) {
  const is = name => label === name;
  const treeDepth = TREE_DEPTH, headMovedMs = HEAD_MOVED_MS, headMovedProofs = HEAD_MOVED_PROOFS;
  const maxPolls = 1, pollMs = 0, resendMs = 0;
  const progress = () => {};
  const sleep = async () => {};
  let tick = 0, scans = 0, made = 0, rechecks = 0;
  const now = () => tick;
  const startHeight = is("oldPin") ? 1024 : is("advanceDuringProof") ? 1026 : 1025;
  const headerChain = { network: { coinProofs: true }, startHeight };
  const originalTip = { number: 2048, hash: new Uint8Array(32).fill(1) };
  const advancedTip = { number: 2049, hash: new Uint8Array(32).fill(2) };
  const syncTip = async () => {
    if ((made && (is("spentDuringProof") || is("forkDuringProof") || is("advanceDuringProof") || is("expiryDuringProof"))) ||
        (sent.length && is("spentDuringRetry"))) return advancedTip;
    return originalTip;
  };
  const headerAt = async (height) => {
    assert.equal(height, originalTip.number);
    return is("forkDuringProof") ? { number: height, hash: new Uint8Array(32).fill(3) } : originalTip;
  };
  const feeForNextBlock = async () => ({ wait: false });
  const feeStillAccepted = async () => {
    rechecks++;
    return !(is("expired") && rechecks === 1) && !(is("lateFee") && rechecks === 2);
  };
  const original = { number: 11n, amount: 100n, position: 23, treeIndex: 1, spent: false };
  const scanKey = async (_key, resamples, expected) => {
    if (expected !== undefined) {
      assert.equal(expected, headerChain);
      assert.equal(resamples, 0);
    }
    const current = { ...original };
    if (scans++ > 0) {
      if (is("otherTree")) current.treeIndex++;
      if (is("otherIndex")) current.position++;
      if (is("otherNumber")) current.number++;
      if (is("otherAmount")) current.amount++;
      if (is("spent") || is("spentDuringProof") || is("spentDuringRetry")) current.spent = true;
      if (is("change")) {
        current.amount = 65n;
        current.number++;
        current.position++;
      }
    }
    const age = is("stale") ? 35 : is("atDepth") ? 34 : 2;
    const tip = await syncTip();
    const found = [
      { ...original, treeIndex: 0, position: 400, spent: true },
      { ...current, position: 300, spent: true },
      current,
    ];
    return { found, chain: { chainId: 91n, settled: 2048 - age, hc: headerChain, tip }, fee: 4n + BigInt(scans) };
  };
  const planReveal = async (_prover, scan) => ({ fee: scan.fee });
  const prover = {
    async request(op, fields) {
      assert.equal(op, "prove");
      assert.equal(fields.number, 11n);
      assert.equal(fields.amount, 100n);
      assert.equal(fields.position, 23);
      assert.equal(fields.out, 30n);
      const id = made++;
      const envelope = Uint8Array.of(id, id + 1);
      return { envelope, txHash: envelope, remainder: { commitment: id } };
    },
  };
  let last;
  const sent = [];
  const waitTaken = async () => last === "L" ? null : { ok: true };
  const rpc = {
    async call(method, [raw]) {
      assert.equal(method, "eth_sendRawTransaction");
      last = schedule[sent.length];
      assert(last);
      const bytes = fromHex(raw);
      assert.deepEqual(bytes, Uint8Array.of(bytes[0], bytes[0] + 1));
      sent.push(bytes[0]);
      if (is("timeout")) tick = 600000;
      if (last === "F") throw { code: SERVER_ERROR, message: WINDOW_FEE_REFUSED };
      if (last === "M") throw { code: SERVER_ERROR, message: HEAD_MOVED };
      if (last === "E") throw new Error("unavailable");
      if (last === "X") return "0x00";
      return raw;
    },
  };

  // EXTRACTED

  const seen = [];
  const args = {
    kind: "partial", recipient: "0x" + "01".repeat(20), out: is("tooMuch") ? 96n : 30n,
    onSent: ({coin}) => seen.push(coin),
  };
  let result, failure;
  try {
    result = await revealAndSend(args);
  } catch (err) {
    failure = err;
    if (err.name === "AssertionError" || err.name === "ReferenceError" || err.name === "TypeError") throw err;
  }
  if (label.includes("During")) {
    assert.equal(made, 1);
    assert.equal(scans, 2);
    if (is("expiryDuringProof")) {
      assert.match(failure.message, /recent checkpoint/);
    } else if (!is("advanceDuringProof")) {
      assert(failure instanceof ChainRefused);
      assert.match(failure.message, is("forkDuringProof") ? /replaced/ : /changed or was spent/);
    }
  }
  assert.deepEqual(sent, expected, label);
  assert.equal(Boolean(result), last === "Y", label);
  assert(seen.every(coin => sameCoin(original, coin)));
  if (is("expired")) assert.equal(made, 2);
  if (label.startsWith("other") || is("spent") || is("change")) assert.equal(made, 1);
  if (is("tooMuch")) assert.equal(made, 0);
  return "  (." + label + ",[" + sent.join(",") + "])";
}

// Also cover movement between a complete proof and its submission.
// These are direct checks of the controller, outside the fee model.
await trial("spentDuringProof", "Y", []);
await trial("spentDuringRetry", "MY", [0]);
await trial("forkDuringProof", "Y", []);
await trial("advanceDuringProof", "Y", [0]);
await trial("expiryDuringProof", "Y", []);

const rows = [];
for (const args of schedules) rows.push(await trial(...args));
writeFileSync("RetryRows.lean", `-- Proof numbers sent by the production retry loop with synthetic responses.
namespace Ghost.Retry

inductive Scenario where
${schedules.map(([name]) => "  | " + name).join("\n")}
  deriving DecidableEq

def observed : List (Scenario × List Nat) := [
${rows.join(",\n")}]

end Ghost.Retry
`);
console.log(`Matched ${rows.length} retry scenarios, including changes of coin and boundary refusals.`);

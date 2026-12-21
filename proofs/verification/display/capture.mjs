// Replay the browser recheck functions. Headers, network replies, the
// clock and proof results are controlled inputs. No requests leave here.
import assert from "node:assert/strict";
import { writeFileSync } from "node:fs";
import { toHex, fromHex, equalBytes, toQuantity } from "./bytes.mjs";
import { MAX_TRANSACTIONS, blockTransactions } from "./rpc.mjs";
import { CONFIRMATIONS } from "./chain.mjs";

// RECEIPT CONSTANT
assert.equal(CONFIRMATIONS, 1);

const bytes = n => fromHex(BigInt(n).toString(16).padStart(64, "0"));
const number = raw => Number(BigInt(toHex(raw)));
const txHash = toHex(bytes(500));
const commitment = bytes(600);
const block = n => ({ number: n, hash: bytes(n + 10), receiptsRoot: bytes(7) });
const status = record => record.stage === "done"
  ? "(some ⟨" + record.block + "," + number(record.blockHash) + "⟩)" : "none";

const cases = [
  // Prior block offset, direct hint offset, recent match offset, disposition.
  ["stay", 0, 0, null, "hold"],
  ["retainedEarly", 26, 0, null, "hold"],
  ["noAgreement", 2, 1, null, "sync"],
  ["wrongNetwork", 2, 1, null, "network"],
  ["lost", 2, null, null, "fork"],
  ["lostThenNew", 2, 1, null, "fork"],
  ["sameHeightNewHash", 4, 4, null, "fork"],
  ["shorter", -2, 1, null, "ok"],
  ["tooHigh", null, -1, null, "ok"],
  ["beforePin", null, 41, null, "ok"],
  ["atPin", null, 40, null, "ok"],
  ["justAfterPin", null, 39, null, "ok"],
  ["atHead", null, 0, null, "ok"],
  ["badReceipt", null, 0, null, "stale"],
  ["badThenHint", null, 0, 8, "stale"],
  ["firstHint", null, null, 0, "ok"],
  ["lastHint", null, null, 15, "ok"],
  ["outsideWindow", null, null, 16, "ok"],
  ["emptyWindow", null, null, null, "ok", 0],
  ["narrowWindow", null, null, 4, "ok", 5],
  ["nearPin", null, null, 5, "ok", 5],
  ["oldStart", null, null, null, "ok", 2 ** 48 - 1, 2 ** 48],
  ["olderChain", null, null, 15, "ok", 2 ** 48 - 1, 2 ** 48],
  ["badRoot", null, 3, null, "root"],
  ["noWork", null, 2, null, "work"],
  ["proofFailed", null, 7, null, "proof"],
  ["tipChanged", null, 0, null, "tip"],
  ["missingState", null, 0, null, "state"],
  ["freshState", null, 0, null, "ok"],
  ["noReply", null, null, 1, "lookup"],
];

async function trial([label, prior, direct, fallback, mode, distance = 40, top = 100]) {
  const treeDepth = 32, start = top - distance, EVIDENCE_BYTES = 4096;
  const chainId = 42;
  const record = {
    stage: prior === null ? "sent" : "done", txHash, commitment, chainId, coin: {},
    block: top - prior, blockHash: bytes(top - prior + (mode === "fork" ? 90 : 10)),
  };
  const before = status(record), ownSent = [record], state = { summon: { lastReveal: record } };
  const tip = block(top);
  const confirmedView = { top, tipHash: toHex(tip.hash), work: 1 };
  const headerChain = {
    network: { coinProofs: true, genesisHash: toHex(bytes(1)) }, startHeight: start,
    chainId: chainId + Number(mode === "network"), known: new Map([[confirmedView.tipHash, tip]]), confirmedView,
  };
  const syncTip = async () => {
    if (mode === "sync") throw new Error("sync");
    return tip;
  };
  let scanned = 0, checked = null, finished = false;
  const headerAt = async n => block(n);
  const chainRange = async (a, b) => {
    assert.equal(a, Math.max(start + 1, top - 15));
    assert.equal(b, top);
    return Array.from({ length: b - a + 1 }, (_, i) => block(a + i));
  };
  const receiptOf = async () => {
    if (mode === "lookup") throw new Error("lookup");
    return direct === null ? null : {
      blockNumber: top - direct, blockHash: bytes(top - direct + (mode === "stale" ? 90 : 10)),
    };
  };
  const rpc = { call: async (method, [hash]) => {
    if (method === "eth_getRawTransactionByBlockHashAndIndex") return "0x01";
    assert.equal(method, "eth_getBlockReceipts");
    const n = Number(BigInt(hash)) - 10;
    // A separate read fetches evidence after a direct transaction hint.
    if (checked === null) {
      assert.equal(n, top - scanned);
      scanned++;
    }
    return [{ transactionHash: fallback !== null && top - fallback === n ? txHash : toHex(bytes(501)) }];
  }};
  const coinProof = async (_, parent) => { checked = parent.number + 1; return {}; };
  const receiptBytes = () => bytes(4);
  const prover = { request: async (kind, arg) => {
    if (kind === "receiptsRoot") return { root: bytes(mode === "root" ? 8 : 7) };
    assert.equal(kind, "confirmCoin");
    assert.equal(arg.height, checked);
    assert.equal(number(arg.blockHash), checked + 10);
    assert.equal(toHex(arg.txHash), txHash);
    assert.equal(arg.commitment, commitment);
    assert.equal(arg.chainId, chainId);
    if (mode === "proof") throw new Error("proof");
    return { stateChecked: mode !== "state", position: 2, treeIndex: 0 };
  }};
  const agreeOnTip = async () => { if (mode === "tip") throw new Error("tip"); };
  const clock = () => 0;
  const checkTipWork = () => {
    if (mode === "work") throw new Error("work");
    finished = true;
  };
  const forgetSpentBalance = () => {};

  // EXTRACTED
  let error;
  try { await recheckSummon(state.summon); } catch (e) { error = e; }
  const errors = {
    sync: "sync", network: "the transaction belongs to another network",
    root: "the receipts do not match the checked block", work: "work", proof: "proof", tip: "tip",
    state: "the worker did not check the coin tree update",
  };
  assert.equal(error?.message, errors[mode], label);
  assert.ok(["sent", "done"].includes(record.stage));
  if (record.stage === "sent") assert.equal(state.summon.pinned, record.coin, label);
  assert.equal(record.txHash, txHash);
  assert.equal(record.commitment, commitment);
  assert.equal(record.chainId, chainId);
  assert.equal(ownSent.length, 1);
  const view = ["sync", "network"].includes(mode) ? "none" : "(some (branch " + top + " " + start + "))";
  const hint = checked === null ? "none" : "(some ⟨" + checked + "," + (checked + 10) + "⟩)";
  return "  ⟨" + before + ", ⟨" + view + ", " + hint + ", " + finished + "⟩, " +
    status(record) + ", " + scanned + "⟩";
}

const rows = await Promise.all(cases.map(trial));
writeFileSync("DisplayRows.lean", `import CurrentBlock

namespace Ghost.Display

def branch (tip start : Nat) : View := ⟨tip,start,fun n => n + 10⟩

structure Observation where
  was : Status
  step : Round
  now : Status
  receiptsRead : Nat

def observed : List Observation := [
${rows.map((line, i) => line + (i + 1 === rows.length ? "" : ",") + " -- " + cases[i][0]).join("\n")}
]

end Ghost.Display
`);

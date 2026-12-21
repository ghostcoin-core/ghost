// The driver supplies deterministic public data and records the network
// calls made by the selected browser function. It never opens a socket.
import assert from "node:assert/strict";
import { writeFileSync } from "node:fs";
import {
  ACCOUNT_EXTRA_GAS, COMMIT_GAS_CAP, PRIORITY_FEE_CAP, MAX_COMMIT_FEE, COMMIT_DATA_BYTES,
  WALLET_APPROVAL, ChainRefused, noPinMessage,
} from "./flow.mjs";
import { MAX_SIGNED_COMMIT_BYTES, WalletRejected, WalletSignFailed, isWalletRejection } from "./wallet-connect.mjs";
import { fromHex, toHex, quantity, toQuantity } from "./bytes.mjs";
import { networkOf } from "./header.mjs";
import { V_MAX, formatGhost, nextBaseFee } from "./chain.mjs";

const caps = [
  ["extraGas", ACCOUNT_EXTRA_GAS], ["gasCap", COMMIT_GAS_CAP],
  ["priorityCap", PRIORITY_FEE_CAP], ["feeCap", MAX_COMMIT_FEE],
  ["envelopeCap", MAX_SIGNED_COMMIT_BYTES], ["dataLength", COMMIT_DATA_BYTES], ["maxAmount", V_MAX],
];
writeFileSync("Caps.lean", `-- Limits read from the browser modules.
namespace Ghost.Approval

${caps.map(([name, n]) => "def " + name + " : Nat := " + n).join("\n")}

end Ghost.Approval
`);

const names = [
  "ok", "exactCost", "overGas", "overPrice", "overNonce", "lowBalance",
  "walletRefused", "wrongSender", "wrongHash", "empty", "oversize", "changed",
  "wrongCheck", "cancelPrompt", "cancelReturn", "cancelVerify", "cancelSend",
  "lookupFail", "lookupFound", "unknownAnswer", "changedCopy", "reuse", "ceilingTip",
  "nonceLast", "anAccountChange", "aProviderChange",
];
const bytes = (n, x) => new Uint8Array(n).fill(x);

async function capture(mode) {
  const same = name => name === mode;
  const inRange = ["ok", "exactCost", "changedCopy", "reuse", "ceilingTip", "nonceLast",
                   "lookupFail", "lookupFound", "unknownAnswer"].includes(mode);
  const chainId = 91n;
  const networks = { "91": { genesisHash: toHex(bytes(32, 1)) } };
  const from = toHex(bytes(20, 2));
  const to = toHex(bytes(20, 3));
  const value = 1000000000000000000n;
  const data = bytes(446, 4);
  data.set([0, 3]);
  const digest = bytes(32, 5);
  const localId = toHex(digest);
  const envelope = bytes(same("empty") ? 0 : same("oversize") ? 16385 : 3, 6);
  const expectedRaw = toHex(envelope);
  const state = { wallet: { address: from } };
  const maxCommitFee = MAX_COMMIT_FEE;
  const nonce = 2n ** 64n - (same("overNonce") ? 1n : same("nonceLast") ? 2n : 93n);
  const estimate = same("overGas") ? 436745n : same("ok") ? 132000n : 436744n;
  const ask = same("ceilingTip") ? 10n ** 40n : same("overPrice") ? 1999999999n : 2000000000n;
  const baseFee = same("overPrice") ? 9000000001n : 9000000000n;
  const balance = value + MAX_COMMIT_FEE - (same("lowBalance") ? 1n : 0n);
  let asking = null;
  let current = true;
  let signs = 0;
  const raw = [], lookups = [];
  const fetchHeader = async () => ({ header: { baseFee, gasUsed: 1n, gasLimit: 2n } });
  const readBalance = async () => balance;
  const requireCurrent = () => { if (!current) throw new Error("cancelled"); };
  const progress = label => {
    if (same("cancelPrompt") && label === WALLET_APPROVAL) current = false;
    if (same("cancelSend") && label === "sending the commit") current = false;
  };
  const rpc = {
    async call(name, args) {
      if (name === "eth_getTransactionCount") return toQuantity(nonce);
      if (name === "eth_estimateGas") return toQuantity(estimate);
      if (name === "eth_maxPriorityFeePerGas") return toQuantity(ask);
      if (name === "eth_sendRawTransaction") {
        raw.push(args[0]);
        if (same("lookupFail") || same("lookupFound")) throw new Error("reply lost");
        return same("unknownAnswer") ? toHex(bytes(32, 99)) : localId;
      }
      if (name === "eth_getTransactionByHash") {
        lookups.push(args[0]);
        if (same("lookupFail")) throw new Error("unavailable");
        return { hash: localId };
      }
      assert.fail(name);
    },
  };
  let connector = {
    async signTransaction(fields) {
      signs++;
      if (same("walletRefused")) throw new Error("declined");
      if (same("cancelReturn")) current = false;
      if (same("anAccountChange")) state.wallet = { address: from };
      if (same("aProviderChange")) connector = null;
      if (same("changedCopy")) {
        fields.genesis.fill(8);
        fields.to.fill(8);
        fields.data.fill(8);
        fields.value = 0n;
      }
      return {
        sender: bytes(20, same("wrongSender") ? 7 : 2),
        txHash: same("wrongHash") ? bytes(31, 5) : digest.slice(),
        envelope,
      };
    },
  };
  const prover = {
    async request(op, {fields, sender, envelope: snapshot}) {
      assert.equal(op, "verifyCommitPayment");
      if (same("changed")) throw new Error("verification failed");
      if (same("cancelVerify")) current = false;
      if (same("reuse")) envelope.fill(9);
      assert.equal(toHex(snapshot), expectedRaw);
      assert.equal(toHex(sender), from);
      assert.equal(toHex(fields.genesis), networks["91"].genesisHash);
      assert.equal(toHex(fields.to), to);
      assert.equal(fields.value, value);
      assert.equal(fields.nonce, nonce);
      assert.equal(fields.gasLimit, estimate + 63256n);
      assert.equal(fields.maxPriorityFeePerGas, 2000000000n);
      assert.equal(fields.maxFeePerGas, 20000000000n);
      assert.deepEqual(fields.data, data);
      return { txHash: same("wrongCheck") ? bytes(32, 55) : digest };
    },
  };

  // EXTRACTED

  let result;
  try {
    result = await sendFromWallet({chainId, value, to, data, at: 91}, requireCurrent);
  } catch (err) {
    if (inRange) throw err;
  }
  assert.equal(signs, ["overGas", "overPrice", "overNonce", "lowBalance", "cancelPrompt"].includes(mode) ? 0 : 1, mode);
  assert.deepEqual(raw, inRange ? [expectedRaw] : [], mode);
  assert.deepEqual(lookups, same("lookupFail") || same("lookupFound") ? [localId] : [], mode);
  if (inRange) {
    assert.equal(result.txHash, localId);
    assert.equal(Boolean(result.uncertain), same("lookupFail") || same("unknownAnswer"));
  } else assert.equal(result, undefined);
  return "  (." + mode + ",⟨" + [value, nonce, estimate, baseFee, ask, balance].join(",") +
    "⟩," + [raw.length,lookups.length,Boolean(result?.txHash),Boolean(result && !result.uncertain)].join(",") + ")";
}

const rows = [];
for (const mode of names) rows.push(await capture(mode));
writeFileSync("SubmissionRows.lean", `-- Observations of the browser function with in-memory callbacks.
import CommitCost

namespace Ghost.Approval

inductive Scenario where
${names.map(x => "  | " + x).join("\n")}
  deriving DecidableEq

def browser : List (Scenario × Offer × Nat × Nat × Bool × Bool) := [
${rows.join(",\n")}]

end Ghost.Approval
`);
console.log(`Observed ${rows.length} commit submission decisions.`);

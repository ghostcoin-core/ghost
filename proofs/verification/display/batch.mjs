// Capture the actual RPC reader with synthetic public block replies. Only
// the transport is simulated. These cases stay below the block-size limit.
import assert from "node:assert/strict";
import { writeFileSync } from "node:fs";
import {
  blockTransactions, createRpc, EVIDENCE_BYTES, MAX_TRANSACTIONS, PUBLIC_ENDPOINTS, TRANSACTION_BATCH,
} from "../../../webapp/src/rpc.mjs";

const hash = "0x" + "81".repeat(32);
const local = PUBLIC_ENDPOINTS[0];
const same = (values) => "[" + values.join(",") + "]";
const answer = (id, result) => ({ id, jsonrpc: "2.0", result });
const idCases = [];
for (const ids of [[1, 2, 3], [3, 2, 1], [2, 3, 1], [1, 2], [2, 2, 1], [1, 4, 3], [0, 1, 2], [1, 2, 3, 4]]) {
  let seen = false;
  const rpc = createRpc(local, { fetch: async (_, init) => {
    assert.deepEqual(JSON.parse(init.body).map((r) => r.id), [1, 2, 3]);
    seen = true;
    return Response.json(ids.map((id) => answer(id, "0x0" + id)));
  } });
  let tx;
  try {
    tx = await blockTransactions(rpc, hash, 3, -1, null);
  } catch (err) {
    assert.match(err.message, /transaction (batch|reply)/);
  }
  assert.ok(seen);
  if (tx) assert.deepEqual(tx.map((b) => b[0]), [1, 2, 3]);
  idCases.push(`(${same(ids)},${Boolean(tx)})`);
}

const sizes = [3, 4, 5, 1, 2];
const large = Array.from({ length: TRANSACTION_BATCH + 2 }, (_, i) => 1 + i % 3);
const costs = [];
for (const [widths, saved, cap] of [
  [sizes, -1, 15], [sizes, 2, 15], [sizes, 2, 14], [sizes, 0, 16], [[1, 0], -1, 3],
  [large, 1, 132], [large, 1, 131],
]) {
  const rpc = createRpc(local, { fetch: async (_, init) => {
    const build = ({ id, params }) => answer(id, "0x" + "01".repeat(widths[Number(BigInt(params[1]))]));
    const req = JSON.parse(init.body);
    return Response.json(Array.isArray(req) ? req.map(build).reverse() : build(req));
  } });
  const raw = saved < 0 ? null : new Uint8Array(widths[saved]);
  let tx;
  try {
    tx = await blockTransactions(rpc, hash, widths.length, saved, raw, cap);
  } catch (err) {
    assert.match(err.message, /oversized transaction evidence/);
  }
  if (tx) assert.deepEqual(tx.map((b) => b.length), widths);
  const left = tx ? "(some " + (cap - tx.reduce((n, b) => n + b.length, 0)) + ")" : "none";
  costs.push(`(${same(widths)},${cap},${left})`);
}

writeFileSync("BatchRows.lean", `-- Generated from the block reader with synthetic input.
import PaymentBatch

namespace Ghost.Display

def limits : Nat × Nat × Nat := (${TRANSACTION_BATCH}, ${MAX_TRANSACTIONS}, ${EVIDENCE_BYTES})

def idRows : List (List Nat × Bool) :=
  [${idCases.join(",\n   ")}]

def costRows : List (List Nat × Nat × Option Nat) :=
  [${costs.join(",\n   ")}]

end Ghost.Display
`);

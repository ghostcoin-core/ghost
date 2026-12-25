// Project the public payment thresholds and run the actual BigInt checks.
// There are no requests to providers and no wallet data in this check.
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { ChainRefused, CHECKPOINT_WINDOW, MAX_TIP_AGE, checkTipWork, coherentHeads } from "../../../webapp/src/flow.mjs";
import { CONFIRMATIONS, SETTLE_DEPTH } from "../../../webapp/src/chain.mjs";
import { NETWORKS, EPOCH_BLOCKS, checkpointKeys } from "../../../webapp/src/header.mjs";
import { PUBLIC_ENDPOINTS, PUBLIC_CHAIN_ID } from "../../../webapp/src/rpc.mjs";

const read = (file) => readFileSync(new URL("../../../" + file, import.meta.url), "utf8");
const fileHash = {
  "webapp/src/app.mjs": "2255e2007acc5694a5e340a8821257cd1c787c8e8f25ea4bfe204f3aa7a79141",
  "webapp/src/flow.mjs": "0cf3c66b008d4a9f43001c670a8feea7d3424d7b2ea6d6fc351f8fb3cbdf8c0c",
  "webapp/src/header.mjs": "9986478171f1e622ca1f7dc51a927f9ceb0925bd1fb6df555b310ba266f5414a",
  "webapp/src/chain.mjs": "0883e79e3e99020c510a07f83cbc58ae1d0afa266e8cba1cba24843c32663399",
  "webapp/src/rpc.mjs": "1e816166bc44eff672f7744bbf09313cbb53a581fc94944558b271fa30a07273",
  "client/src/seal.rs": "d03c73ff713e3877b1ec5b393dc068ffbcaae213ce327e88dd2b01ced5145191",
};
for (const [name, expected] of Object.entries(fileHash)) {
  if (createHash("sha256").update(read(name)).digest("hex") !== expected) {
    throw new Error("Check the confirmation model against " + name);
  }
}
function single(source, pattern) {
  const matches = [...source.matchAll(pattern)];
  if (matches.length !== 1) throw new Error("Check projection of " + pattern);
  return Number(matches[0][1]);
}
const flow = read("webapp/src/flow.mjs");
const client = read("client/src/seal.rs");
const entry = NETWORKS[PUBLIC_CHAIN_ID];
if (!entry.coinProofs || entry.pin !== null ||
    single(client, /const EPOCH_BLOCKS: u64 = (\d+);/g) !== EPOCH_BLOCKS) {
  throw new Error("Check the public confirmation network");
}

// The tip check and the coin scan have separate loops. Keep the
// projected retry count bound to the tip and check the scan separately.
const tipLoop = flow.slice(flow.indexOf("  async function syncTip("),
  flow.indexOf("\n  }", flow.indexOf("  async function syncTip(")));
const scanLoop = flow.slice(flow.indexOf("  async function scanKey("),
  flow.indexOf("\n  }", flow.indexOf("  async function scanKey(")));
const retryPattern = /if \(resamples >= (\d+)\)/g;
if (single(scanLoop, retryPattern) !== 2) throw new Error("Review recovery resampling");

const params = {
  chainId: Number(PUBLIC_CHAIN_ID),
  blockTime: entry.params.blockTime,
  drift: entry.params.futureDrift,
  window: CHECKPOINT_WINDOW,
  prepareLimit: single(flow, /const PREPARE_HEADERS = (\d+);/g),
  maxAge: MAX_TIP_AGE,
  multiplier: single(checkTipWork.toString(), /(\d+)n \* work < periods \* start\.difficulty/g),
  lead: single(flow, /const MAX_SOURCE_LEAD = (\d+);/g),
  attemptsAfterFirst: single(tipLoop, retryPattern),
  publicAge: single(flow, /const MAX_PUBLIC_AGE = (\d+);/g),
  readSpan: single(flow, /const MAX_OBSERVATION = (\d+);/g),
  origins: new Set(PUBLIC_ENDPOINTS.map((s) => new URL(s).origin)).size,
  sources: PUBLIC_ENDPOINTS.length,
  display: CONFIRMATIONS,
  depth: SETTLE_DEPTH,
  epoch: EPOCH_BLOCKS,
  lag: single(client, /const EPOCH_LAG: u64 = (\d+);/g),
};
console.log("namespace Ghost.Witness\n");
for (const [name, value] of Object.entries(params)) {
  if (!Number.isSafeInteger(value) || value <= 0) throw new Error("Invalid " + name);
  console.log("def " + name + " : Nat := " + value);
}

// Include future starts on each side of the drift allowance and enough
// accumulated work to distinguish BigInt arithmetic from JS Number.
const cases = [
  [-31, -30, 1], [-30, -30, 1], [-29, -30, 0], [0, 0, 0], [1, 0, 1],
  [29, 0, 1], [30, 0, 1], [59, 0, 1], [60, 0, 4096], [60, 0, 4097],
  [90, 0, 8192], [90, 0, 8193], [3600, 601, 1000000], [3600, 600, 1000000],
  [3600, -31, 1000000], [3600, -30, 1000000], [30720, 0, 4190463],
  [30720, 0, 4190464], [30720, 0, 9000000], [30721, 0, 9000000],
];
const start = { timestamp: 100000n, difficulty: 16385n };
const oldWork = (1n << 96n) + 7n;
const network = { ...entry, pin: { totalWork: String(oldWork) } };
const lines = cases.map(([elapsed, age, added]) => {
  const now = start.timestamp + BigInt(elapsed);
  const tip = { timestamp: now - BigInt(age) };
  let ok = true;
  try {
    checkTipWork(start, network, tip, oldWork + BigInt(added), Number(now));
  } catch (err) {
    if (!(err instanceof ChainRefused)) throw err;
    ok = false;
  }
  return "(" + [Number(now), tip.timestamp, added, ok].join(",") + ")";
});
console.log("\ndef sampleStart : Nat := " + start.timestamp);
console.log("def sampleDifficulty : Nat := " + start.difficulty);
console.log("def priorWork : Nat := " + oldWork);
console.log("def timeCases : List (Nat × Nat × Nat × Bool) :=\n  [" + lines.join(",\n   ") + "]");
const heights = [1, 8192, 8193, 8448, 8449, 16384, 16385, 16640, 16641, 5256000,
  4294967629, Number.MAX_SAFE_INTEGER];
const pairs = heights.map((h) => "(" + h + ",[" + checkpointKeys(h).join(",") + "])");
console.log("\ndef keyCases : List (Nat × List Nat) :=\n  [" + pairs.join(",\n   ") + "]");
// Compared after the parser and ancestry checks. Synthetic identifiers
// have time floor(id / 10). Two hashes can have the same timestamp.
const bytes = id => {
  const value = new Uint8Array(32);
  new DataView(value.buffer).setUint32(28, id);
  return value;
};
const sample = id => ({ hash: bytes(id), timestamp: BigInt(Math.floor(id / 10)) });
const tip = { ...sample(10000), number: 100 };
const path = ids => ids.map((id, i) => ({
  ...sample(id), number: tip.number + i + 1, parentHash: bytes(i ? ids[i-1] : 10000),
}));
const rows = [
  [[], [], 1000, 1000], [[10010], [], 1000, 1000],
  [[10010], [10010, 10020], 1000, 1030], [[10010, 10020], [10010], 1000, 1001],
  [[10010, 10020], [10010, 10020], 1000, 1000],
  [[10010], [10011], 1000, 1000], [[10010], [10011, 10021], 1000, 1000],
  [[10010, 10020], [10011], 1000, 1000], [[10010, 10020], [10010, 10021], 1000, 1000],
  [[10001], [], 1000, 1000], [[], [10010, 10011], 1000, 1000],
  [[], [10010, 10020, 10030], 1000, 1000],
  [[10300], [], 1000, 1000], [[], [10310], 1000, 1000],
  [[], [], 970, 970], [[], [], 969, 969], [[], [], 1330, 1330], [[], [], 1331, 1331],
  [[], [], 1001, 1000], [[], [], 1000, 1031],
].map(([a, b, from, to]) => {
  const ok = coherentHeads(tip, [path(a),path(b)], from, to, params.drift);
  return " ([" + a + "],[" + b + "]," + from + "," + to + "," + ok + ")";
});
console.log("\ndef publicCases : List (List Nat × List Nat × Nat × Nat × Bool) :=\n  [" + rows.join(",\n  ") + "]");
console.log("\nend Ghost.Witness");

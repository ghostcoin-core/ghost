// Offline acceptance check for the native publisher. The public fixture
// contains only headers. Never contact a real node during this check.
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { makePin, verifySeals } from "./make-pin.mjs";
import { readHeader, NETWORKS } from "../src/header.mjs";
import { toHex } from "../src/bytes.mjs";

const blocks = JSON.parse(await readFile(new URL("../test/fixtures/public-testnet-headers.json", import.meta.url)));
const fetch = async (_url, { body }) => Response.json(JSON.parse(body).map(({ id, method, params }) => {
  assert.ok(["eth_chainId", "eth_blockNumber", "eth_getBlockByNumber"].includes(method));
  const result = method === "eth_chainId" ? "0x" + (6777972).toString(16) :
    method === "eth_blockNumber" ? blocks.at(-1).number : blocks[Number(BigInt(params[0]))];
  return { jsonrpc: "2.0", id, result };
}));
const height = blocks.length - 1;
const first = await makePin({ fetch, height: 12 });
const end = await makePin({ fetch, height, verifiedStart: first });
assert.equal(end.height, height);
assert.equal(end.hash, blocks.at(-1).hash);
assert.equal(BigInt(end.totalWork), blocks.reduce((work, block) => work + BigInt(block.difficulty), 0n));
const genesis = NETWORKS[end.chainId].genesisHash;
assert.deepEqual(end.keyBlocks, [[0, genesis]]);
const headers = blocks.slice(12).map((block) => toHex(readHeader(block).rlp).slice(2));
assert.throws(() => verifySeals(first, headers, { ...end, totalWork: "1" }), /native header chain/);
assert.throws(() => verifySeals(first, headers.slice(1), end), /incomplete/);
await assert.rejects(makePin({ fetch, height: 11, verifiedStart: first }), /rollback/);
await assert.rejects(makePin({ fetch, height, verifiedStart: { ...first, hash: genesis } }), /hash mismatch/);
await assert.rejects(makePin({ fetch, height, verifiedStart: { ...first, chainId: "1" } }), /network/);
await assert.rejects(makePin({ fetch, height, endpoints: ["https://example.com/a", "https://example.com/b"] }), /distinct/);
console.log("verified real headers from genesis and across a checkpoint");

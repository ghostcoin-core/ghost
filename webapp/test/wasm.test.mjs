// The WebAssembly module against the golden vectors of spec 01 and spec 05,
// and its refusals.

import assert from "node:assert/strict";
import test from "node:test";

import { concat, fromHex, toHex, word } from "../src/bytes.mjs";
import { receiptBytes } from "../src/flow.mjs";
import { HEADER_FIELDS, readHeader, rlpList, rlpString } from "../src/header.mjs";
import { Ghost } from "../src/wasm.mjs";
import { loadModule } from "./support/env.mjs";
import { TEST_CHAIN_PARAMS } from "./support/fake-node.mjs";

const ghost = await loadModule();

// The example words key of spec 01, as its digit view.
const VECTOR_KEY = "0000 0001 7807 3186 0627 7000 4496 0722 5683 7659 2200 7423 2963 7303 1997 5454 7598 3699 7944 0671 6812";
// The retired twelve-group key of spec 01's vectors, refused now.
const OLD_KEY = "1111 2222 3333 4444 5555 6666 7777 8888 9999 0000 1234 0417";
// The two leaves of spec 05, section 11's tree vectors.
const LEAF_A = "562d92a92bb8f2b3b772b55220a5ee26f189bedc0f4bfa513205df1545029458";
const LEAF_B = "93312061656298f41cd5a9f116d070b38b0acf5f8d968c58e32170f70e7aed15";

test("tree roots match spec 05, section 11", () => {
  assert.equal(toHex(ghost.treeRoots(new Uint8Array(0)).root), "0x8e66512042388a7863d500c4f96861466ae48b9d64ea1e10ec382c31aa61b5a8");
  const two = fromHex(LEAF_A + LEAF_B);
  const { root, pageRoots } = ghost.treeRoots(two);
  assert.equal(toHex(root), "0x142c6bdf0882396330f9942ddd49df5d860b05a5218dad1ce6ef8e69238b6ec5");
  assert.deepEqual(pageRoots.map(toHex), ["0x06d032e35a1f30a5773c38d9631f5e4ec069786f4d22131ef0bbba75acf2b717"]);
  const prefixes = ghost.prefixRoots(two, 0, 2).map(toHex);
  assert.equal(prefixes[0], "0x8e66512042388a7863d500c4f96861466ae48b9d64ea1e10ec382c31aa61b5a8");
  assert.equal(prefixes[2], toHex(root));
  assert.equal(prefixes[1], toHex(ghost.treeRoots(fromHex(LEAF_A)).root));
});

test("two roots give the last matching counts, including older, empty and missing prefixes", () => {
  const leaves = Uint8Array.from({ length: 32 * 2050 }, (_, i) => i ^ (i >>> 8));
  const copy = leaves.slice();
  const all = ghost.prefixRoots(leaves, 0, 2050);
  const absent = new Uint8Array(32).fill(0x31);
  for (const [before, after] of [
    [0, 1], [1025, 1026], [1026, 2049], [2000, 2050], [2048, 2048],
    [1899, 9], [null, 42], [2050, null], [null, null],
  ]) {
    const args = { leaves, parent: all[before] ?? absent, block: all[after] ?? absent };
    assert.deepEqual(ghost.coinPrefixCounts(args), { before, after });
  }
  const args = { leaves: new Uint8Array(), parent: all[0], block: absent };
  assert.deepEqual(ghost.coinPrefixCounts(args), { before: 0, after: null });
  assert.throws(() => ghost.coinPrefixCounts({ ...args, block: absent.slice(1) }), /expected 32 bytes/);
  assert.throws(() => ghost.coinPrefixCounts({ ...args, leaves: leaves.slice(1) }), /records of 32/);
  assert.throws(() => ghost.call("ghost_coin_prefix_counts", new Uint8Array(67)));
  assert.deepEqual(leaves, copy);
});

test("coin boundaries check the requested counts in order through the final leaf", () => {
  const leaves = Uint8Array.from({ length: 32 * 259 }, (_, i) => (i * 7 + Math.floor(i / 32)) % 256);
  const all = ghost.prefixRoots(leaves, 0, 259);
  const point = (n, root = all[n]) => {
    const bytes = new Uint8Array(36);
    new DataView(bytes.buffer).setUint32(0, n);
    bytes.set(root, 4);
    return bytes;
  };
  const counts = [0, 1, 3, 4, 12, 127, 128, 129, 255, 256, 259];
  const boundaries = concat(counts.map((n) => point(n, ghost.treeRoots(leaves.subarray(0, 32 * n)).root)));
  const check = (...rows) => ghost.checkCoinPrefixes(leaves, concat(rows));
  ghost.checkCoinPrefixes(new Uint8Array(), point(0));
  check(point(259));
  check(...all.map((root, n) => point(n, root)));
  check(boundaries);
  for (let i = 0; i < counts.length; i += 1) {
    const wrong = boundaries.slice();
    wrong[36 * i + 4 + (i % 32)] ^= 1;
    assert.throws(() => check(wrong), /differs from its header/);
  }
  assert.throws(() => check(point(127, all[128]), point(259)), /after 127 leaves/);
  assert.throws(() => check(point(4), point(4), point(259)), /not increasing/);
  assert.throws(() => check(point(3), point(1), point(259)), /not increasing/);
  assert.throws(() => check(point(260, all[259])), /outside the leaves/);
  assert.throws(() => check(point(258)), /whole coin tree/);
  assert.throws(() => check(), /whole coin tree/);
  assert.throws(() => check(boundaries.subarray(1)), /records of 36 bytes/);
  assert.throws(() => ghost.prefixRoots(leaves, 7, 6), /outside the leaves/);
  assert.deepEqual(ghost.prefixRoots(leaves, 120, 138), all.slice(120, 139));
  check(boundaries);
});

// Spec 05, vector header-block-one-example, as the JSON-RPC names its fields.
const BLOCK_ONE = {
  parentHash: "0x039d14f59db29e2e76c8ed76f90b70de42e48f8a67dba060b363501af50e3ba4",
  sha3Uncles: "0x1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347",
  miner: "0x00000000000000000000000000000000000004d2",
  stateRoot: `0x${"11".repeat(32)}`,
  transactionsRoot: `0x${"22".repeat(32)}`,
  receiptsRoot: `0x${"33".repeat(32)}`,
  logsBloom: `0x${"00".repeat(256)}`,
  difficulty: "0x1000000",
  number: "0x1",
  gasLimit: "0x1c9c380",
  gasUsed: "0x1ec30",
  timestamp: "0x6b37040e",
  extraData: "0x",
  mixHash: `0x${"44".repeat(32)}`,
  nonce: "0x0102030405060708",
  baseFeePerGas: "0x342770c0",
  coinTreeRoot: "0x142c6bdf0882396330f9942ddd49df5d860b05a5218dad1ce6ef8e69238b6ec5",
  dataTreeRoot: "0xdfc2bf39581c30d2cf1f025586af2f821524daa2e496fea9f950731202f3237a",
  dataMarkerRoot: "0xf121b372119409a7d6fda684a14ab815c7ef9a07ba48f50ff59ea5fc62d36e4f",
  // Decision 0004's lookup fields, as ghost-node's 23-item block one vector
  // (core/types/header_ghost_test.go, vectorBlockOneRLP) sets them.
  coinLookupRoot: `0x${"55".repeat(32)}`,
  dataLookupRoot: `0x${"66".repeat(32)}`,
  coinMarkerRoot: `0x${"77".repeat(32)}`,
  lookupDigest: `0x${"88".repeat(32)}`,
};
// The hash of ghost-node's 23-item vectorBlockOneRLP.
const BLOCK_ONE_HASH = "0x68eb471fe6875c480f46165f4648587fe54382aeac9e4ef6d92dbb6e2bd45cc4";
// Spec 05's hash of the same header in the 19 items before the lookup fields.
const SPEC_05_BLOCK_ONE_HASH = "0x81ca961404b518ee3ded78ebee1c4e23eba18b7c86515b6471e970cfed8538f4";

test("a header's RLP and hash match ghost-node's 23-item vector of spec 05's block one", () => {
  const { rlp, values } = readHeader(BLOCK_ONE);
  assert.equal(values.number, 1n);
  assert.equal(values.baseFeePerGas, 875_000_000n);
  assert.match(toHex(rlp), /^0xf902e8a0039d14f5/);
  assert.match(
    toHex(rlp),
    new RegExp(
      "84342770c0a0142c6bdf0882396330f9942ddd49df5d860b05a5218dad1ce6ef8e69238b6ec5a0dfc2bf39581c30d2cf1f025586af2f821524daa2e496fea9f950731202f3237aa0f121b372119409a7d6fda684a14ab815c7ef9a07ba48f50ff59ea5fc62d36e4f" +
        ["55", "66", "77", "88"].map((b) => `a0${b.repeat(32)}`).join("") +
        "$",
    ),
  );
  assert.equal(toHex(ghost.keccak256(rlp)), BLOCK_ONE_HASH);
  assert.notEqual(BLOCK_ONE_HASH, SPEC_05_BLOCK_ONE_HASH);
  // Any changed field changes the hash: a coin root, a base fee.
  const otherRoot = { ...BLOCK_ONE, coinTreeRoot: BLOCK_ONE.coinTreeRoot.replace(/5$/, "4") };
  assert.notEqual(toHex(ghost.keccak256(readHeader(otherRoot).rlp)), BLOCK_ONE_HASH);
  assert.throws(() => readHeader({ ...BLOCK_ONE, dataTreeRoot: undefined }), /no dataTreeRoot/);
  assert.throws(() => readHeader({ ...BLOCK_ONE, coinTreeRoot: BLOCK_ONE.coinTreeRoot.slice(0, -2) }), /expected 32 bytes/);
  assert.throws(() => readHeader({ ...BLOCK_ONE, extraData: `0x${"00".repeat(33)}` }), /longer than 32/);
  assert.throws(() => readHeader({ ...BLOCK_ONE, number: `0x1${"0".repeat(16)}` }), /out of range/);
});

// Spec 05, vector header-genesis-example, as the JSON-RPC names its fields.
const GENESIS = {
  parentHash: `0x${"00".repeat(32)}`,
  sha3Uncles: "0x1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347",
  miner: `0x${"00".repeat(20)}`,
  stateRoot: "0x56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421",
  transactionsRoot: "0x56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421",
  receiptsRoot: "0x56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421",
  logsBloom: `0x${"00".repeat(256)}`,
  difficulty: "0x1000000",
  number: "0x0",
  gasLimit: "0x1c9c380",
  gasUsed: "0x0",
  timestamp: "0x6b3703f0",
  extraData: "0x000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f",
  mixHash: `0x${"00".repeat(32)}`,
  nonce: "0x0000000000000000",
  baseFeePerGas: "0x3b9aca00",
  coinTreeRoot: "0x8e66512042388a7863d500c4f96861466ae48b9d64ea1e10ec382c31aa61b5a8",
  dataTreeRoot: "0x3d5cea4ec4750f6e39c05a6464043afed27b95090a4d93a304d88204e9a3fe03",
  dataMarkerRoot: "0x0ef484d17824d5fefb2533c70af81a3267af1169dd091395ad7607762aeee0a3",
  // The lookup fields every Ghost genesis carries (ghost-node,
  // core/types/header_ghost_test.go, genesisLookup).
  coinLookupRoot: "0x994a8bc5ba72f53f4449d4981c3ea8294d504b148afa58abec873819b143554b",
  dataLookupRoot: "0xc0ad355e8462fbe6093fa0ac37c0afc450b36cbe679bb7de3050a9a1b2cddece",
  coinMarkerRoot: "0x84e7c602ab3870f46bf300eff5581ae88029f7c58afb3758a652e0129e9e85cc",
  lookupDigest: "0x9217af84b49597c35c570275e095d6a0245cab03c6f0126ce995acaa5023cd7b",
};
// The hash of ghost-node's 23-item vectorGenesisRLP.
const GENESIS_HASH = "0xd264783ad6bc9ecb24f05d9b7bff1a20c78daad504f755751f07e19d5ec1bf3d";
// Spec 05's hash of the genesis example in the 19 items before the lookup
// fields: the format the node and this page refuse now.
const SPEC_05_GENESIS_HASH = "0x039d14f59db29e2e76c8ed76f90b70de42e48f8a67dba060b363501af50e3ba4";
const LOOKUP_FIELDS = ["coinLookupRoot", "dataLookupRoot", "coinMarkerRoot", "lookupDigest"];

test("the header RLP has 23 items: dataMarkerRoot as field 18, then the four lookup fields", () => {
  assert.equal(HEADER_FIELDS.length, 23);
  assert.deepEqual(HEADER_FIELDS[18], ["dataMarkerRoot", "fixed", 32]);
  assert.equal(HEADER_FIELDS[17][0], "dataTreeRoot");
  assert.deepEqual(
    HEADER_FIELDS.slice(19),
    LOOKUP_FIELDS.map((name) => [name, "fixed", 32]),
  );

  // The last item of the RLP is the 32-byte lookup digest; each lookup field
  // is in the hash.
  const { rlp, values } = readHeader(BLOCK_ONE);
  assert.equal(toHex(values.dataMarkerRoot), BLOCK_ONE.dataMarkerRoot);
  assert.equal(toHex(rlp.slice(-33)), `0xa0${BLOCK_ONE.lookupDigest.slice(2)}`);
  for (const name of ["dataMarkerRoot", ...LOOKUP_FIELDS]) {
    const changed = { ...BLOCK_ONE, [name]: `${BLOCK_ONE[name].slice(0, -1)}0` };
    assert.notEqual(toHex(ghost.keccak256(readHeader(changed).rlp)), BLOCK_ONE_HASH, `${name} is in the hash`);
    assert.throws(() => readHeader({ ...BLOCK_ONE, [name]: undefined }), new RegExp(`no ${name}`));
    assert.throws(() => readHeader({ ...BLOCK_ONE, [name]: BLOCK_ONE[name].slice(0, -2) }), /expected 32 bytes/);
  }

  // A node on the old code serves no lookup fields: its header is refused.
  const old = Object.fromEntries(Object.entries(BLOCK_ONE).filter(([name]) => !LOOKUP_FIELDS.includes(name)));
  assert.throws(() => readHeader(old), /the header has no coinLookupRoot/);

  // The client library's header chain starts from the 23-item genesis and
  // refuses the 19 items before the lookup fields (spec 05's genesis
  // example, whose own hash it is), 22 items or 24.
  const params = { ...TEST_CHAIN_PARAMS, startDifficulty: 0x1000000 };
  const genesis = readHeader(GENESIS).rlp;
  assert.equal(toHex(ghost.keccak256(genesis)), GENESIS_HASH);
  assert.equal(toHex(ghost.chainStart({ params, start: { header: genesis } })), GENESIS_HASH);
  const payload = genesis.slice(3);
  const nineteen = rlpList([payload.slice(0, -4 * 33)]);
  assert.equal(toHex(ghost.keccak256(nineteen)), SPEC_05_GENESIS_HASH);
  const twentyTwo = rlpList([payload.slice(0, -33)]);
  const twentyFour = rlpList([payload, rlpString(new Uint8Array(32))]);
  for (const header of [nineteen, twentyTwo, twentyFour]) {
    assert.throws(() => ghost.chainStart({ params, start: { header } }), /the header does not have 23 fields/);
  }
});

test("the tree check accepts matching data and refuses a changed leaf or root", () => {
  const two = fromHex(LEAF_A + LEAF_B);
  const { root, pageRoots } = ghost.treeRoots(two);
  ghost.treeCheck({ pageRoots: pageRoots[0], leaves: two, root });
  const changed = Uint8Array.from(two);
  changed[40] ^= 1;
  assert.throws(() => ghost.treeCheck({ pageRoots: pageRoots[0], leaves: changed, root }), /page 0 does not match/);
  const otherRoot = Uint8Array.from(root);
  otherRoot[0] ^= 1;
  assert.throws(() => ghost.treeCheck({ pageRoots: pageRoots[0], leaves: two, root: otherRoot }), /header's coin root/);
  assert.throws(() => ghost.treeCheck({ pageRoots: new Uint8Array(0), leaves: two, root }), /do not fill/);
});

const random = (n) => crypto.getRandomValues(new Uint8Array(n));
const u64 = (n) => {
  const out = new Uint8Array(8);
  new DataView(out.buffer).setBigUint64(0, BigInt(n));
  return out;
};
const u32 = (n) => {
  const out = new Uint8Array(4);
  new DataView(out.buffer).setUint32(0, n);
  return out;
};
const text = (t) => {
  const b = new TextEncoder().encode(t);
  return concat([u32(b.length), b]);
};

test("a version 1 commit is refused", () => {
  const amount = 10n ** 18n;
  for (const version of [1, 3]) {
    assert.throws(() => ghost.commit({ version, chainId: 7n, amount, seed: random(32), key: VECTOR_KEY }), /unknown commit version/);
  }
  // The module itself refuses version 1, whatever the JavaScript side passes.
  const input = concat([Uint8Array.of(1), u64(7n), word(amount), random(32), text(VECTOR_KEY)]);
  assert.throws(() => ghost.call("ghost_commit", input), /unknown commit version/);
  assert.equal(ghost.constants().commitPayloadBytes, 446);
  assert.equal(Object.keys(ghost.constants()).length, 2, "no version 1 payload length");

  const commit = ghost.commit({ chainId: 7n, amount, seed: random(32), key: VECTOR_KEY });
  const fingerprint = commit.payload.slice(2, 34);
  assert.equal(toHex(ghost.coinCommitment(fingerprint, amount, 2)), toHex(commit.commitment));
  assert.throws(() => ghost.coinCommitment(fingerprint, amount, 1), /unknown commit version/);
  const raw = concat([fingerprint, word(amount), Uint8Array.of(1)]);
  assert.throws(() => ghost.call("ghost_coin_commitment", raw), /unknown commit version/);
});

test("a coin without a salt is refused by the prover", () => {
  const chainId = 7n;
  const amount = 10n ** 18n;
  const commit = ghost.commit({ chainId, amount, seed: random(32), key: VECTOR_KEY });
  const leaves = commit.commitment;
  const { root } = ghost.treeRoots(leaves);
  const args = {
    chainId,
    domain: new Uint8Array(32),
    root,
    recipient: new Uint8Array(20).fill(1),
    out: 1n,
    fee: 1n,
    number: 0n,
    amount,
    position: 0,
    leaves,
    seed: random(32),
    zk: random(32),
    key: VECTOR_KEY,
    newKey: ghost.newKey(random(32)),
  };
  // A partial reveal, a full one (nothing left) and a claim of the coin,
  // its salt left out.
  for (const change of [{ kind: "partial" }, { kind: "partial", out: amount - 1n }, { kind: "claim", out: 0n }]) {
    assert.throws(() => ghost.prove({ ...args, ...change, salt: null }), /a coin without a salt cannot be revealed/);
  }
  // A decoy (kind 2 and 3) whose salt record says "no salt" is refused too,
  // before any proof work.
  for (const kind of [2, 3]) {
    const input = concat([
      u64(chainId),
      new Uint8Array(32),
      Uint8Array.of(kind),
      root,
      new Uint8Array(20).fill(1),
      word(kind === 3 ? 0n : 1n),
      word(1n),
      u64(0n),
      word(3n),
      u32(0),
      new Uint8Array(17),
      u32(1),
      leaves,
      random(32),
      random(32),
      text(VECTOR_KEY),
      ...(kind === 3 ? [text(args.newKey)] : []),
    ]);
    assert.throws(() => ghost.call("ghost_prove", input), /a coin without a salt cannot be revealed/);
  }
});

test("a commit is of data version 3 by default, its note 380 bytes, its salt fresh each time", () => {
  const seed = () => crypto.getRandomValues(new Uint8Array(32));
  const a = ghost.commit({ chainId: 7n, amount: 10n ** 18n, seed: seed(), key: VECTOR_KEY });
  const b = ghost.commit({ chainId: 7n, amount: 10n ** 18n, seed: seed(), key: VECTOR_KEY });
  assert.equal(a.payload.length, ghost.constants().commitPayloadBytes);
  assert.equal(a.payload.length, 446);
  assert.equal(toHex(a.payload.slice(0, 2)), "0x0003");
  assert.equal(a.payload.slice(50, 430).length, 380);
  assert.notEqual(toHex(a.payload.slice(34, 50)), toHex(b.payload.slice(34, 50)), "a fresh salt");
  assert.notEqual(toHex(a.commitment), toHex(b.commitment), "so a fresh commitment from the same key");
  assert.notEqual(toHex(a.marker), toHex(b.marker));
  assert.equal(toHex(ghost.coinCommitment(a.payload.slice(2, 34), 10n ** 18n, 2)), toHex(a.commitment));
});

test("restore finds the committed coin from its note and passes over others", () => {
  const chainId = 7n;
  const commit = ghost.commit({ chainId, amount: 10n ** 18n, seed: random(32), key: VECTOR_KEY });
  const salt = commit.payload.slice(34, 50);
  const stranger = new Uint8Array(32 + 380).fill(3);
  const records = new Uint8Array([...stranger, ...commit.commitment, ...commit.payload.slice(50, 430)]);
  const salts = [null, salt];
  let found = ghost.restore({ chainId, key: VECTOR_KEY, records, salts, markers: new Uint8Array(0) });
  assert.equal(found.length, 1);
  assert.equal(found[0].position, 1);
  assert.equal(found[0].amount, 10n ** 18n);
  assert.equal(found[0].spent, false);
  assert.equal(toHex(found[0].salt), toHex(salt), "the coin's salt as served beside its leaf");
  found = ghost.restore({ chainId, key: VECTOR_KEY, records, salts, markers: commit.marker });
  assert.equal(found[0].spent, true);
  // Another chain's note does not open.
  assert.equal(ghost.restore({ chainId: 8n, key: VECTOR_KEY, records, salts, markers: new Uint8Array(0) }).length, 0);
  // One salt (or none) per leaf.
  assert.throws(() => ghost.restore({ chainId, key: VECTOR_KEY, records, salts: [null], markers: new Uint8Array(0) }), /one salt/);
});

test("restore reports the coin tree it was asked about and refuses nothing it could read", () => {
  const chainId = 7n;
  const commit = ghost.commit({ chainId, amount: 10n ** 18n, seed: random(32), key: VECTOR_KEY });
  const salt = commit.payload.slice(34, 50);
  const stranger = new Uint8Array(32 + 380).fill(3);
  const records = new Uint8Array([...stranger, ...commit.commitment, ...commit.payload.slice(50, 430)]);
  const ask = (more) => ghost.restore({ chainId, key: VECTOR_KEY, records, salts: [null, salt], markers: new Uint8Array(0), ...more });
  // Not named, the tree is tree 0.
  let found = ask({});
  assert.equal(found.length, 1);
  assert.deepEqual([found[0].treeIndex, found[0].position], [0, 1]);
  // Named, the coin reports that tree, at its position in it.
  found = ask({ treeIndex: 2 });
  assert.equal(found.length, 1);
  assert.deepEqual([found[0].treeIndex, found[0].position], [2, 1]);
  assert.equal(found[0].amount, 10n ** 18n);
  assert.equal(toHex(found[0].salt), toHex(salt));
  // The last index a u32 holds is read as itself.
  assert.equal(ask({ treeIndex: 0xffffffff })[0].treeIndex, 0xffffffff);
  // An index that is not a u32 is refused before the module is called.
  for (const treeIndex of [-1, 2 ** 32, 1.5]) {
    assert.throws(() => ask({ treeIndex }), /32-bit unsigned/);
  }
  // The module reads the tree index right after the chain id: its own
  // output names the tree, between the amount and the position.
  const input = concat([
    u64(chainId),
    u32(5),
    text(VECTOR_KEY),
    u32(2),
    records,
    u32(2),
    new Uint8Array(17),
    Uint8Array.of(1),
    salt,
    u32(0),
  ]);
  const out = ghost.call("ghost_restore", input);
  const view = new DataView(out.buffer);
  assert.equal(view.getUint32(0), 1, "one coin");
  assert.equal(view.getUint32(4 + 8 + 32), 5, "its tree index");
  assert.equal(view.getUint32(4 + 8 + 32 + 4), 1, "its position");
  assert.equal(out.length, 4 + 8 + 32 + 4 + 4 + 32 + 32 + 1 + 17);
});

test("both scans keep the caller's bytes and return matches in input order with their spent status", () => {
  const chainId = 7n;
  const key = VECTOR_KEY;
  const coins = [1, 2, 3].map((n) => ghost.commit({ chainId, key, amount: BigInt(n), seed: new Uint8Array(32).fill(n) }));
  const entries = coins.map(({ commitment, payload }, i) => ({
    position: [0xffffffff, 9, 0][i],
    leaf: commitment,
    note: payload.subarray(50, 430),
    salt: payload.subarray(34, 50),
  }));
  const args = {
    chainId, key, treeIndex: 3,
    records: concat(entries.flatMap(({ leaf, note }) => [leaf, note])),
    salts: entries.map(({ salt }) => salt),
    markers: concat([coins[2].marker, coins[0].marker, coins[2].marker]),
  };
  const saved = structuredClone({ args, entries });
  const found = ghost.restore(args);
  assert.deepEqual(found.map((coin) => [coin.position, coin.amount, coin.spent]), [[0, 1n, true], [1, 2n, false], [2, 3n, true]]);
  const expected = found.map((coin, i) => ({ ...coin, position: entries[i].position }));
  assert.deepEqual(ghost.restoreAt({ ...args, entries: entries.values() }), expected);
  assert.throws(() => ghost.restore({ ...args, key: OLD_KEY }), /not a valid Phantom Key/);
  assert.throws(() => ghost.restoreAt({ ...args, entries, markers: args.markers.subarray(1) }), /records of 32/);
  assert.deepEqual({ args, entries }, saved);
  assert.deepEqual(ghost.restoreAt({ ...args, entries }), expected);
});

test("a bad final salt, overflowing count, truncation or trailing byte refuses the entire scan", () => {
  const prefix = [u64(7n), u32(0), text(VECTOR_KEY)];
  const coin = ghost.commit({ chainId: 7n, key: VECTOR_KEY, amount: 1n, seed: new Uint8Array(32) });
  const leaf = concat([coin.commitment, coin.payload.subarray(50, 430)]);
  const salt = concat([Uint8Array.of(1), coin.payload.subarray(34, 50)]);
  const badSalt = Uint8Array.of(2, ...new Uint8Array(16));
  for (const name of ["ghost_restore", "ghost_restore_at"]) {
    const scan = (last) => concat([
      ...prefix, u32(2),
      ...(name === "ghost_restore" ? [leaf, leaf, u32(2), salt, last] : [u32(0), leaf, salt, u32(1), leaf, last]),
      u32(0),
    ]);
    const ok = scan(salt);
    for (const [bytes, reason] of [
      [concat([...prefix, u32(0xffffffff)]), /input is too long/],
      [scan(badSalt), /unknown salt kind/],
      [ok.slice(0, -1), /input is too short/],
      [concat([ok, Uint8Array.of(0)]), /bytes left over/],
    ]) {
      assert.throws(() => ghost.call(name, bytes), reason);
      assert.ok(bytes.every((byte) => byte === 0));
    }
    assert.deepEqual(ghost.call(name, ok).slice(0, 4), u32(2));
  }
});

test("temporary key bytes are cleared on allocation or module failure", () => {
  const memory = new WebAssembly.Memory({ initial: 1 });
  const raw = text(VECTOR_KEY);
  const fail = new Ghost({ ghost_alloc() { throw new Error("allocation failed"); } });
  assert.throws(() => fail.call("ghost_restore", raw), /allocation failed/);
  assert.ok(raw.every((byte) => byte === 0));
  let freed = false;
  const broken = new Ghost({
    memory,
    ghost_alloc: () => 8,
    ghost_restore(ptr, len) {
      assert.ok(new Uint8Array(memory.buffer, ptr, len).some((b) => b !== 0));
      memory.grow(1);
      throw new Error("scan stopped");
    },
    ghost_free(ptr, len) {
      assert.ok(new Uint8Array(memory.buffer, ptr, len).every((b) => b === 0));
      freed = true;
    },
  });
  const records = new Uint8Array(412).fill(7);
  assert.throws(() => broken.restore({ chainId: 7n, key: VECTOR_KEY, records, markers: new Uint8Array(0) }), /scan stopped/);
  assert.ok(freed);
  assert.ok(records.every((byte) => byte === 7));
});

test("keys: new keys are 24 words, typed keys are checked, errors hold no word or digit", () => {
  const key = ghost.newKey(crypto.getRandomValues(new Uint8Array(32)));
  assert.match(key, /^[a-z]+( [a-z]+){23}$/);
  assert.deepEqual(ghost.checkKey(key), { format: "words", groups: 21 });
  assert.deepEqual(ghost.checkKey(VECTOR_KEY.replaceAll(" ", "-")), { format: "words", groups: 21 });
  const bad = VECTOR_KEY.slice(0, -1) + "8";
  assert.throws(() => ghost.checkKey(bad), (err) => /group 21/.test(err.message) && !/\d{4}/.test(err.message));
  assert.throws(() => ghost.checkKey("1234"), /has 84 digits, not 4/);
  // The digit keys of twelve and twenty-four groups are refused, and nothing
  // is derived from them.
  assert.throws(() => ghost.checkKey(OLD_KEY), /has 84 digits, not 48/);
  assert.throws(() => ghost.checkKey(`${OLD_KEY} ${OLD_KEY}`), /has 84 digits, not 96/);
  assert.throws(() => ghost.keyDigits(OLD_KEY), /not a valid Phantom Key/);
  assert.throws(() => ghost.commit({ chainId: 7n, amount: 1n, seed: new Uint8Array(32), key: OLD_KEY }), /not 48/);
  assert.notEqual(ghost.newKey(crypto.getRandomValues(new Uint8Array(32))), key);
  // The digit view of a words key: 21 groups, which open the same key.
  const digits = ghost.keyDigits(key);
  assert.match(digits, /^\d{4}( \d{4}){20}$/);
  assert.deepEqual(ghost.checkKey(digits), { format: "words", groups: 21 });
  assert.equal(ghost.keyDigits(VECTOR_KEY), VECTOR_KEY);
});

test("the tree-state rule takes a settled candidate at or above the leaf's block, its own root included", () => {
  const a = new Uint8Array(32).fill(1);
  const b = new Uint8Array(32).fill(2);
  // Two blocks deep is enough, at any height: no epoch block.
  assert.equal(ghost.chooseTreeState({ tip: 7, leafHeight: 4, leafRoot: a, height: 5, root: b }), true);
  // A root equal to the leaf block's, or the leaf's own block, counts too:
  // nobody else has to commit first.
  assert.equal(ghost.chooseTreeState({ tip: 7, leafHeight: 4, leafRoot: a, height: 5, root: a }), true);
  assert.equal(ghost.chooseTreeState({ tip: 7, leafHeight: 5, leafRoot: a, height: 5, root: a }), true);
  // Not yet 2 deep, or below the leaf's block: wait.
  assert.equal(ghost.chooseTreeState({ tip: 6, leafHeight: 4, leafRoot: a, height: 5, root: b }), false);
  assert.equal(ghost.chooseTreeState({ tip: 6, leafHeight: 5, leafRoot: a, height: 5, root: a }), false);
  assert.equal(ghost.chooseTreeState({ tip: 7, leafHeight: 6, leafRoot: a, height: 5, root: b }), false);
});

test("a malformed envelope is refused before any proof work", () => {
  const { envelopeBytes } = ghost.constants();
  // The version 2 reveal, with its 380-byte remainder note and 16-byte
  // remainder tag: the node's GhostRevealEnvelopeSize.
  assert.equal(envelopeBytes, 1 + 190 + 1_638_400 + 380 + 16);
  assert.equal(envelopeBytes, 1_638_987);
  const domain = new Uint8Array(32);
  assert.throws(() => ghost.decodeEnvelope({ chainId: 7n, domain, envelope: new Uint8Array(100) }), /expected size/);
  const envelope = new Uint8Array(envelopeBytes);
  envelope[0] = 0x50;
  // Version 1 is refused.
  envelope[2] = 0x01;
  assert.throws(() => ghost.decodeEnvelope({ chainId: 7n, domain, envelope }), /version/);
  envelope[2] = 0x02;
  assert.throws(() => ghost.decodeEnvelope({ chainId: 7n, domain, envelope }), /chain/);
});

// --- Block receipts ---

const EMPTY_TRIE = "0x56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421";
const COIN_TREE_ACCOUNT = "0x67686f7374000000000000000000000000000001";
const tagTopic = (tag) => toHex(ghost.keccak256(concat([Uint8Array.of(tag.length), new TextEncoder().encode(tag)])));
const be32 = (n) => Uint8Array.of(n >>> 24, (n >>> 16) & 0xff, (n >>> 8) & 0xff, n & 0xff);

test("a receipt from eth_getBlockReceipts is encoded as its block's receiptsRoot covers it", () => {
  // A legacy receipt with no log: 0xf90108, status 0x01, gas 0x825208, the
  // bloom (0xb90100 and 256 bytes) and the empty log list 0xc0.
  const plain = { type: "0x0", status: "0x1", cumulativeGasUsed: "0x5208", logsBloom: `0x${"00".repeat(256)}`, logs: [] };
  assert.equal(toHex(receiptBytes(plain)), `0xf9010801825208b90100${"00".repeat(256)}c0`);
  // Typed: the type byte first. A failed receipt's status is empty (0x80).
  assert.equal(toHex(receiptBytes({ ...plain, type: "0x52" })), `0x52f9010801825208b90100${"00".repeat(256)}c0`);
  assert.equal(toHex(receiptBytes({ ...plain, status: "0x0" })), `0xf9010880825208b90100${"00".repeat(256)}c0`);
  // A log: [address, [topics], data].
  const log = { address: COIN_TREE_ACCOUNT, topics: [`0x${"ab".repeat(32)}`], data: "0x0102" };
  const withLog = toHex(receiptBytes({ ...plain, logs: [log] }));
  assert.ok(withLog.endsWith(`f83a94${COIN_TREE_ACCOUNT.slice(2)}e1a0${"ab".repeat(32)}820102`), withLog);
  for (const bad of [
    { ...plain, type: undefined },
    { ...plain, type: "0x80" },
    { ...plain, status: "0x2" },
    { ...plain, logsBloom: "0x00" },
    { ...plain, logs: null },
    { ...plain, logs: [{ ...log, address: "0x01" }] },
    { ...plain, logs: [{ ...log, topics: ["0x01"] }] },
    null,
  ]) {
    assert.throws(() => receiptBytes(bad), Error, JSON.stringify(bad));
  }
  assert.equal(toHex(ghost.receiptsRoot([])), EMPTY_TRIE, "no receipts: the empty trie");
  const one = ghost.receiptsRoot([receiptBytes(plain)]);
  assert.notEqual(toHex(one), toHex(ghost.receiptsRoot([receiptBytes({ ...plain, cumulativeGasUsed: "0x5209" })])));
  assert.notEqual(toHex(one), toHex(ghost.receiptsRoot([receiptBytes(plain), receiptBytes(plain)])));
});

// Genesis and block 1, which holds a salted commit (position 0, its 380-byte
// note in a 468-byte log) and a reveal (its remainder at position 1, spending
// `marker`, its 156-byte note in a 248-byte log and zero-padded to 380 in the
// tree), with their receipts in the node's log layout.
function receiptsChain() {
  const leaf = new Uint8Array(32).fill(0xa1);
  const note = new Uint8Array(380).fill(0xa2);
  const salt = new Uint8Array(16).fill(0xa3);
  const remainder = new Uint8Array(32).fill(0xb1);
  const remainderNote = new Uint8Array(156).fill(0xb2);
  const paddedNote = concat([remainderNote, new Uint8Array(224)]);
  const marker = new Uint8Array(32).fill(0xc1);
  const receipt = (topics, data, gas) => ({
    type: "0x50",
    status: "0x1",
    cumulativeGasUsed: gas,
    logsBloom: `0x${"00".repeat(256)}`,
    logs: [
      { address: `0x${"11".repeat(20)}`, topics: [], data: "0x" },
      { address: COIN_TREE_ACCOUNT, topics, data: toHex(data) },
    ],
  });
  const commit = receipt([tagTopic("ghost/commit-receipt/v1")], concat([be32(0), be32(0), leaf, word(5n), note, salt]), "0x1");
  const reveal = receipt(
    [tagTopic("ghost/reveal-receipt/v1"), toHex(marker)],
    concat([be32(0), be32(1), remainder, remainderNote, new Uint8Array(20).fill(0x22), word(1n)]),
    "0x2",
  );
  const receipts = [commit, reveal].map(receiptBytes);
  const draft = (number, parentHash, receiptsRoot) =>
    readHeader({
      ...BLOCK_ONE,
      parentHash: toHex(parentHash),
      number: `0x${number.toString(16)}`,
      receiptsRoot: toHex(receiptsRoot),
    }).rlp;
  const genesis = draft(0, new Uint8Array(32), fromHex(EMPTY_TRIE));
  const block = draft(1, ghost.keccak256(genesis), ghost.receiptsRoot(receipts));
  return {
    genesis,
    block,
    receipts,
    hashes: [ghost.keccak256(genesis), ghost.keccak256(block)],
    records: concat([leaf, note, remainder, paddedNote]),
    salts: [salt, null],
    marker,
  };
}

// One leaf with its note, as a page carries it.
const RECORD = 32 + 380;

test("block receipts check against their header's receiptsRoot, and the leaves, notes, salts and markers against them", () => {
  const c = receiptsChain();
  ghost.receiptsAdd([
    { header: c.genesis, receipts: [] },
    { header: c.block, receipts: c.receipts },
  ]);
  const scan = { hashes: c.hashes, fromGenesis: true, start: 0, records: c.records, salts: c.salts, markerBlocks: 2, markers: c.marker };
  const saved = structuredClone(scan);
  ghost.receiptsCheck(scan);

  // A receipt dropped, reordered or changed gives another root.
  for (const receipts of [c.receipts.slice(1), [...c.receipts].reverse(), [c.receipts[0], Uint8Array.from(c.receipts[1], (b, i) => (i === 300 ? b ^ 1 : b))]]) {
    assert.throws(() => ghost.receiptsAdd([{ header: c.block, receipts }]), /the receipts of block 1: the receipts do not match the header's receipts root/);
  }

  const changed = (bytes, at) => Uint8Array.from(bytes, (b, i) => (i === at ? b ^ 1 : b));
  const refusals = [
    [{ hashes: [c.hashes[0].slice(0, 31), concat([c.hashes[0].slice(31), c.hashes[1]])] }, /block hash is 32 bytes/],
    [{ markerBlocks: 2 ** 32 + 2 }, /32-bit/],
    [{ start: 2 ** 32 }, /32-bit/],
    [{ salts: null }, /one salt/],
    [{ records: changed(c.records, 100) }, /the note at position 0 differs from its receipt/],
    [{ records: changed(c.records, 400) }, /the note at position 0 differs from its receipt/],
    [{ records: changed(c.records, RECORD + 5) }, /the leaf at position 1 differs from its receipt/],
    // The reveal's note with a byte of its padding set is not its record.
    [{ records: changed(c.records, 2 * RECORD - 1) }, /the note at position 1 differs from its receipt/],
    [{ salts: [null, null] }, /the salt at position 0 differs from its receipt/],
    [{ salts: [c.salts[0], c.salts[0]] }, /the salt at position 1 differs from its receipt/],
    [{ records: c.records.slice(0, RECORD), salts: [c.salts[0]] }, /the leaf at position 1 is missing/],
    [{ records: concat([c.records, c.records.slice(0, RECORD)]), salts: [...c.salts, null] }, /position 2 is not in the receipts/],
    [{ records: concat([c.records.slice(RECORD), c.records.slice(0, RECORD)]), salts: [null, c.salts[0]] }, /position 0 differs/],
    [{ markers: new Uint8Array(0) }, /spent marker 0 is missing/],
    [{ markers: concat([c.marker, c.marker]) }, /spent marker 1 is not in the receipts/],
    [{ markers: new Uint8Array(32) }, /spent marker 0 differs from its receipt/],
    // The markers read at genesis cannot hold block 1's.
    [{ markerBlocks: 1 }, /spent marker 0 is not in the receipts/],
    // Blocks out of order, a block whose receipts were not checked, none.
    [{ hashes: [...c.hashes].reverse() }, /does not follow/],
    [{ hashes: [c.hashes[0], new Uint8Array(32)] }, /have not been checked/],
    [{ hashes: [] }, /do not cover the scan/],
  ];
  for (const [change, refusal] of refusals) assert.throws(() => ghost.receiptsCheck({ ...scan, ...change }), refusal, String(refusal));
  assert.deepEqual(scan, saved);
  ghost.receiptsCheck(scan);

  // From a pinned block 1 with one leaf before it: the run starts at
  // position 1, and the markers before the start are not the receipts' to
  // say, only the last ones are.
  const pinned = { ...scan, hashes: [c.hashes[1]], fromGenesis: false, start: 1, records: c.records.slice(RECORD), salts: [null], markerBlocks: 1 };
  ghost.receiptsCheck({ ...pinned, markers: concat([new Uint8Array(32).fill(9), c.marker]) });
  assert.throws(() => ghost.receiptsCheck({ ...pinned, markers: new Uint8Array(0) }), /spent marker 0 is missing/);
  assert.throws(() => ghost.receiptsCheck({ ...pinned, markers: concat([c.marker, new Uint8Array(32)]) }), /differs from its receipt/);
});

test("receipt block numbers cannot wrap from the last possible height to zero", () => {
  const make = (number, parentHash) => readHeader({ ...BLOCK_ONE, number, parentHash, receiptsRoot: EMPTY_TRIE }).rlp;
  const last = make("0xffffffffffffffff", toHex(new Uint8Array(32)));
  const first = make("0x0", toHex(ghost.keccak256(last)));
  ghost.receiptsAdd([last, first].map((header) => ({ header, receipts: [] })));
  const hashes = [last, first].map((header) => ghost.keccak256(header));
  const scan = { hashes, fromGenesis: false, start: 0, records: new Uint8Array(0), salts: [], markerBlocks: 2, markers: new Uint8Array(0) };
  assert.throws(() => ghost.receiptsCheck(scan), /does not follow/);
});

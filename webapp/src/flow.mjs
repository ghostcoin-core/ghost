// The app's flow controller: Vanish with the save check, Summon and Claim.
// It touches no DOM, so the headless test drives exactly what the page
// drives; app.mjs only renders its state and forwards the user's input.
//
// What it talks to:
//
// - the chosen node endpoint, by JSON-RPC: headers, which the worker's header
//   chain adopts only once their difficulty and proof-of-work seal check,
//   from the start this build pins for the network; the coin tree from
//   authenticated receipts on the public network, otherwise in whole
//   pages (unchanged pages can come from earlier checked receipts),
//   block receipts by block hash and raw transactions by
//   block hash and transaction index for checking an action the page
//   sent. It also reads transaction receipts and sends the transaction. No request names a key, a commitment, a position or
//   a marker; the reveal itself carries only public fields. Every leaf, note
//   and salt a scan reads is checked against the block receipts, the spent
//   markers are taken from those receipts' reveal logs, and the receipts are
//   checked against the receiptsRoot of the headers the page's chain holds,
//   before the key is tried on a note;
// - the background worker (prover.mjs), which holds the WebAssembly module
//   and receives a key's words (or their 21 digit groups) for the length of
//   one request;
// - the connected wallet (wallet-connect.mjs), which holds the account's
//   key and signs the commit's account transaction when the user approves
//   it there.
//
// A new Phantom Key is 24 words, the client library's default: a 256-bit
// secret, so it stays strong even against a quantum search. Its coin's
// commit is data format 0x0003: a fresh per-coin salt in the clear beside `F`
// and the 380-byte note of note version 3, whose capsule is the empty rule's,
// then the key's 16-byte lookup tag of number 0 (446 bytes); the node keeps
// the tag in its lookup index and serves the salt beside the leaf, the app
// hands it to restore, and the reveal and the claim pass the coin's salt to the
// prover. A key is only ever words or their 21 digit groups: the digit keys
// of twelve or twenty-four groups are refused.
//
// The wallet is connected, not built in: a connector (wallet-connect.mjs)
// whose wallet holds a quantum-safe account key (ML-DSA-44, spec 09,
// section 9). The commit is an account transaction (type 0x52) the wallet
// signs and the app sends with eth_sendRawTransaction; the app never sees a
// seed or an account key, and no elliptic-curve key is used. Summon pays to
// any 20-byte address and needs no wallet.
//
// A Phantom Key lives only in this object's memory: it is never written to
// browser storage, a file, a cookie or a server, and it is dropped as soon
// as the step that needs it is done. The connection is not remembered
// either.

import { checkedHex, concat, equalBytes, fromHex, quantity, toHex, toQuantity, word } from "./bytes.mjs";
import {
  CONFIRMATIONS,
  MIN_VANISH_FEES,
  SETTLE_DEPTH,
  feeForNextBlock,
  feeStillAccepted,
  formatGhost,
  minVanishFor,
  nextBaseFee,
  parseAddress,
  parseGhost,
  settledHeight,
} from "./chain.mjs";
import { HEADER_FIELDS, NETWORKS, loadNetworks, networkOf, readHeader, rlpList, rlpString } from "./header.mjs";
import { isWorkerTimeout } from "./prover.mjs";
import { blockOfPosition, checkRecord, createBlockSets, findRecord } from "./receipts-at.mjs";
import {
  DEFAULT_ENDPOINT, EVIDENCE_BYTES, HEADER_BATCH, HEADER_LIMIT, MAX_TRANSACTIONS, PUBLIC_CHAIN_ID, PUBLIC_ENDPOINTS, SERVER_ERROR,
  answersChain, blockTransactions, createRpc, validateEndpoint,
} from "./rpc.mjs";
import { MAX_SIGNED_COMMIT_BYTES, WalletRejected, WalletSignFailed, isWalletRejection } from "./wallet-connect.mjs";

// The coin commit entry address of the internal network ("ghost" in ASCII,
// then 5; ghost-node params/ghost/privaccounts.go). It stays a setting next
// to the endpoint.
export const DEFAULT_COMMIT_ENTRY = "0x67686f7374000000000000000000000000000005";
export const ZERO_ADDRESS = "0x0000000000000000000000000000000000000000";
// Leaves (or markers) per page of wallet tree data (spec 05, section 8).
export const PAGE_LEAVES = 4096;
// Bound the session index to at most 1,048,576 references to public logs.
const MAX_SAVED_PAGES = 256;
// Leaves of one coin tree (spec 05, section 3): 2^32. A full tree is final
// and the next leaf goes to position 0 of the next tree index. createFlow
// takes another count, and another depth (treeDepth, TREE_DEPTH below), only
// to talk to a node whose trees are smaller, as a recovery test of a
// rollover needs; the release never sets either.
export const LEAVES_PER_TREE = 2 ** 32;
// The coin tree logs of a block's receipts (client/src/receipts.rs, after
// ghost-node docs/private-transactions.md, "Receipts"): the coin tree
// account as address; a commit log has the topic K("ghost/commit-receipt/v1")
// and the tree index (4), position (4), leaf (32), `v` (32), note (380) and
// the commit's salt (16); a reveal log has the marker as its second topic
// and the tree index, position, remainder (32), the remainder note,
// recipient (20) and amount out (32). The ordinary reveal the app sends
// (type 0x50, version 0x0002, spec 10, section 4) binds a 380-byte note
// version 3, and its log carries that note whole. The node writes both
// reveal versions under the one topic K("ghost/reveal-receipt/v1") and tells
// them apart by data length (ghost-node core/ghostpriv/reveal.go,
// revealLogSize and revealLogSizeV1): 472 bytes with the 380-byte note for
// version 2, 248 bytes with the 156-byte note for version 1, which the tree
// stores zero-padded to 380 bytes, so its record holds it so. The scan of a
// chain whose coin tree has rolled over reads them here
// (checkTreesAgainstReceipts).
const COIN_TREE_ACCOUNT = "0x67686f7374000000000000000000000000000001";
const COMMIT_RECEIPT_TAG = "ghost/commit-receipt/v1";
const REVEAL_RECEIPT_TAG = "ghost/reveal-receipt/v1";
const POLICY_REVEAL_RECEIPT_TAG = "ghost/policy-reveal-receipt/v1";
const EMPTY_RECEIPTS_ROOT = "0x56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421";
// Recent header window below the settled block for fee and retry rules.
// Receipt checks start at a verified empty coin tree.
export const LEAF_WINDOW = 32;
// Every note in the tree is 380 bytes (note version 3, spec 10, section 3.2),
// the remainder note of the app's version 2 reveal among them; a version 1
// reveal's remainder note is 156 bytes, stored zero-padded.
const NOTE_BYTES = 380;
const REVEAL_NOTE_BYTES = 156;
const SALT_BYTES = 16;
// The data format of the commit the app sends.
export const COMMIT_DATA_VERSION = Uint8Array.of(0x00, 0x03);
// The commit the app sends: version 0x0003, F, the salt, the note and the
// key's lookup tag (the node's ghostpriv.SaltedCommitDataSize), 446 bytes.
const COMMIT_LOOKUP_TAG_BYTES = 16;
export const COMMIT_DATA_BYTES = 2 + 32 + SALT_BYTES + NOTE_BYTES + COMMIT_LOOKUP_TAG_BYTES;
// Words the user re-types before a new key is used, out of its 24.
export const SAVE_CHECK_GROUPS = 3;
export const KEY_WORDS = 24;
// What an account transaction adds to the intrinsic gas of a type 0x02
// transaction, which eth_estimateGas counts: 16 gas for each byte of scheme,
// public key and signature, and 3,000 for the ML-DSA-44 check (ghost-node
// params/ghost/accounttx.go). Counted for a rescue-key account (scheme
// 0x0003, the wallet's default): 2 + 1,344 + 2,420 bytes, 63,256 gas. That
// also covers a scheme 0x0001 account (2 + 1,312 + 2,420 bytes, 62,744 gas);
// unused gas is not charged.
export const ACCOUNT_EXTRA_GAS = 63_256n;
// Local bounds on what the endpoint's answers can make the wallet sign, so
// a dishonest endpoint cannot turn a commit into a large fee: the gas limit
// of a commit, the priority fee per gas, and the most a commit's gas can
// cost in all (0.01 GHOST by default, a setting of createFlow). The app
// refuses to sign above them.
export const COMMIT_GAS_CAP = 500_000n;
export const PRIORITY_FEE_CAP = 2_000_000_000n;
export const MAX_COMMIT_FEE = 10n ** 16n;
// Local bound on the window fee a reveal or claim may pay automatically
// (0.1 SPECTER by default, a setting of createFlow): a reveal's fee is paid
// from the coin inside the proof rather than a wallet signature prompt, and
// fee-window transitions re-prove automatically.
export const MAX_REVEAL_FEE = 10n ** 17n;
// The progress while the connected wallet shows the commit for the user to
// approve; the page's waiting screen reads it.
export const WALLET_APPROVAL = "approve the Vanish in your wallet";
// The JSON-RPC code of a request the wallet does not know: a wallet without
// ghost_newReceiveAddress answers it so.
const METHOD_NOT_FOUND = -32601;
// Times a reveal is proved again when the fee window changes meanwhile, a
// send the node refuses as not the window fee (WINDOW_FEE_REFUSED) included.
const FEE_ATTEMPTS = 3;
// The node's refusal of a reveal it could not check while new blocks kept
// arriving (ghost-node's ghostpool): a transient, not a verdict on the
// reveal. One proof's envelope is sent at most HEAD_MOVED_SENDS times while
// the node answers only that; before each resend the app waits a fixed
// `resendMs` and reads the tip once. It never waits for the tip to hold
// still: a node that seals a block every few milliseconds never does.
export const HEAD_MOVED = "chain head kept moving while the reveal was checked";
export const HEAD_MOVED_SENDS = 5;
// The node's refusal of a reveal whose fee is not the fee of the window the
// node checks it in ("reveal fee is not the window fee: have F, want G"): the
// window moved on between the app's quote and the send. It is a changed fee,
// not a verdict on the reveal, so the app counts it as one (FEE_ATTEMPTS),
// quotes the fee again and proves again.
export const WINDOW_FEE_REFUSED = "reveal fee is not the window fee";
// A node whose head keeps moving can refuse every send of one proof: the
// same envelope then never lands. Once a proof's HEAD_MOVED_SENDS sends are
// all refused (or taken and let go), the reveal is proved again, of the same
// coin, for the tree state and fee of the tip by then. The app keeps going so
// for up to HEAD_MOVED_MS from the first proof, and at most HEAD_MOVED_PROOFS
// proofs, before the last refusal surfaces: a node that seals a block every
// 20 ms can refuse dozens of sends in a row and still take a later one, so
// the bound is a generous wait, not a few seconds.
export const HEAD_MOVED_PROOFS = 200;
export const HEAD_MOVED_MS = 600_000;
const RESEND_MS = 250;
// A refused proof is proved again at once, rather than sent again, when the
// block whose root it proves against is more than this many blocks below the
// tip: that root is no longer among the headers a new scan reads (the
// settled block and LEAF_WINDOW blocks below it), so a new proof is made
// against the settled root of the tip by then. The last proof allowed is
// sent its HEAD_MOVED_SENDS times whatever its root.
export const STALE_ROOT_DEPTH = SETTLE_DEPTH + LEAF_WINDOW;
// The node can also take a reveal and let it go before any block holds it:
// its pool checks every reveal it holds again on each new head and drops one
// that fails (ghostpool Reset). Once the tip is this many blocks past a taken
// send with no receipt, the app asks whether the node still holds it.
const HELD_BLOCKS = 2;
// Times a receipt that names a replaced block is read again before the
// transaction counts as dropped by a reorganisation.
const REREADS = 3;
// Each path has at most 65 nodes of 532 bytes. The bound includes hex
// encoding and the remaining RPC fields. The slots are public constants.
const STATE_BYTES = 3 * 1024 * 1024;
const COIN_SLOTS = Object.freeze(Array.from({ length: 36 }, (_, n) => "0x" + n.toString(16).padStart(64, "0")));
// A public release normally trails the tip by 32 to a few hundred blocks.
// Missing or stale releases cannot silently turn into a sync from genesis.
export const CHECKPOINT_WINDOW = 1024;
// Client policy for public payment confirmations. These thresholds do
// not change block validity. Bound elapsed time independently of any
// height reported by a node, even on a previously opened page.
export const MAX_TIP_AGE = 600;
const MAX_SOURCE_LEAD = 2;
const MAX_OBSERVATION = 30;
// A separate availability limit for a public reading, in seconds.
// This is never a timer for releasing money or accepting a proof.
const MAX_PUBLIC_AGE = 330;
const SOURCE_TIMEOUT = 5000;
// One short prefix while the user backs up a new key. Leave the rest to
// the normal foreground sync. Yield the worker after each seal.
const PREPARE_HEADERS = 64;
const RELOAD_PIN = "a recent verified starting block is unavailable; reload the page to get the latest checkpoint";

function checkStart(start, network, now) {
  const age = BigInt(now) - start.timestamp;
  if (age < -BigInt(network.params.futureDrift) || age > BigInt(network.params.blockTime * CHECKPOINT_WINDOW)) {
    throw new ChainRefused(RELOAD_PIN);
  }
}

// Count only work checked by the local header chain above its start.
// Allow a fourfold slowdown from the pin rate and one drift interval
// for clock skew. A fresh timestamp alone never buys acceptance.
export function checkTipWork(start, network, tip, totalWork, now) {
  checkStart(start, network, now);
  const time = BigInt(now);
  const { blockTime, futureDrift } = network.params;
  if (time - tip.timestamp > BigInt(MAX_TIP_AGE) || tip.timestamp > time + BigInt(futureDrift)) {
    throw new ChainRefused("the checked tip is out of date or the device clock is wrong; no confirmation");
  }
  const periods = (time - start.timestamp - BigInt(futureDrift)) / BigInt(blockTime);
  const work = totalWork - BigInt(network.pin.totalWork);
  if (work <= 0n || 4n * work < periods * start.difficulty) {
    throw new ChainRefused("too little checked work since the checkpoint for the elapsed time; no confirmation");
  }
}

// Each path starts immediately above the selected header. These are
// observations only. Never add their work or use them as confirmations.
export function coherentHeads(tip, paths, started, now, futureDrift) {
  if (paths.length < 2 || !Number.isSafeInteger(started) || !Number.isSafeInteger(now) ||
      now < started || now - started > MAX_OBSERVATION) return false;
  const latest = BigInt(now) + BigInt(futureDrift);
  if (BigInt(now) - tip.timestamp > BigInt(MAX_PUBLIC_AGE) || tip.timestamp > latest) return false;
  const shared = [];
  for (const path of paths) {
    if (path.length > MAX_SOURCE_LEAD) return false;
    let parent = tip;
    for (const [i, head] of path.entries()) {
      if (head.number !== parent.number + 1 || !equalBytes(head.parentHash, parent.hash) ||
          head.timestamp <= parent.timestamp || head.timestamp > latest) return false;
      if (shared[i] && !equalBytes(head.hash, shared[i])) return false;
      shared[i] = head.hash;
      parent = head;
    }
  }
  return true;
}

async function coinProof(rpc, block) {
  const response = await rpc.call("eth_getProof", [
    COIN_TREE_ACCOUNT, COIN_SLOTS, { blockHash: toHex(block.hash), requireCanonical: true },
  ], STATE_BYTES);
  const bad = () => new Error("the endpoint did not return a complete coin state proof");
  if (response?.address?.toLowerCase() !== COIN_TREE_ACCOUNT ||
      !Array.isArray(response.storageProof) || response.storageProof.length !== COIN_SLOTS.length) throw bad();
  const path = (nodes) => {
    if (!Array.isArray(nodes) || nodes.length > 65) throw bad();
    return nodes.map((hex) => {
      if (typeof hex !== "string" || hex.length < 4 || hex.length > 1066) throw bad();
      return fromHex(hex);
    });
  };
  // The verifier derives even zero values from the paths, never from
  // response.storageHash or the node's descriptions of the slot values.
  const slots = response.storageProof.map((slot, i) => {
    if (slot?.key?.toLowerCase() !== COIN_SLOTS[i]) throw bad();
    return path(slot.proof);
  });
  return { account: path(response.accountProof), slots };
}

// Headers the worker's chain is given in one request at most.
const CHAIN_BATCH = 256;
// Flush before reading the next block once the worker has this many
// receipt bytes waiting. A single block still has its own transport cap.
const RECEIPT_BATCH_BYTES = 8 * 1024 * 1024;
const STREAM_BATCH_BYTES = 1024 * 1024;
// A checked block frame from the worker: height, block and parent hashes,
// coin and marker roots, then a count of (tree, position, commitment, note,
// salt record, amount or marker) entries. Both integers in an entry are u32.
const FRAME_HEADER = 8 + 4 * 32 + 4;
const FRAME_SALT = 4 + 4 + 32 + NOTE_BYTES;
const FRAME_AMOUNT = FRAME_SALT + 1 + SALT_BYTES;
const FRAME_RECORD = FRAME_AMOUNT + 32;
// More headers than this to seal-check (about 330 ms each in a browser) and
// the page is far behind its pin: they are then given to the worker in
// batches of FAR_BATCH, and the progress names how many are checked
// (headersStage), so a wait of minutes says what it is doing.
export const SEAL_CHECK_BOUND = 500;
const FAR_BATCH = 32;
// The progress stages of a far-behind sync, fixed words with the counts.
export const headersStage = (checked, total) => `checking headers: ${checked} of ${total}`;
export const readingStage = (read) => `reading headers: ${read}`;

// Times a header dated ahead of the page's clock is offered again, and the
// longest wait before each, in seconds.
const AHEAD_WAITS = 3;
const AHEAD_WAIT_S = 30;

// What the page says when the endpoint's chain does not pass the header
// chain's check: a seal that is not valid, a wrong difficulty, a start that
// is not the pinned one, a header the chain cannot place. Uncertain means
// refused: the app then shows no confirmation and takes no step that
// depends on the headers.
export const POW_FAILED = "the endpoint's chain failed the proof-of-work check";
const NO_CONFIRMATIONS = "so the app shows no confirmations from it and takes no step that depends on its blocks";

export class ChainRefused extends Error {}

export function noPinMessage(chainId) {
  return (
    `this build has no pinned start for network ${chainId}: without one the app cannot check the endpoint's chain, ` +
    "so it shows no confirmations and takes no step that depends on its blocks"
  );
}

function powFailed(detail) {
  return new ChainRefused(`${POW_FAILED} (${detail}), ${NO_CONFIRMATIONS}`);
}

// What the page says when the endpoint's coin tree does not match the block
// receipts of the page's header chain: a leaf, note or salt the receipts do
// not show, a missing, repeated or reordered page, a receipts root that
// differs, a malformed coin tree log, a block whose receipts cannot be
// fetched, or a start the page cannot place in the tree. The spent markers
// come from those receipts, not from the endpoint. Uncertain means refused:
// the scan stops before the key is tried on any note, so nothing the endpoint
// sees afterwards depends on the key.
export const RECEIPTS_FAILED = "the endpoint's coin tree does not match the block receipts";
const KEY_UNUSED = "so the app takes nothing from it and uses the key for nothing";

function receiptsRefused(detail) {
  return new ChainRefused(`${RECEIPTS_FAILED} (${detail}), ${KEY_UNUSED}`);
}

// The big-endian bytes of an integer, with no leading zero byte.
function intBytes(value) {
  const out = [];
  for (let v = value; v > 0n; v >>= 8n) out.unshift(Number(v & 0xffn));
  return Uint8Array.from(out);
}

// A receipt as eth_getBlockReceipts returns it, in its consensus encoding
// (the one its block's receiptsRoot covers): the type byte for a typed
// receipt, then the RLP of [status, cumulativeGasUsed, logsBloom, logs],
// each log [address, topics, data]. Anything not in that shape is refused;
// whether the bytes are the block's is the receipts root's to say.
export function receiptBytes(receipt) {
  if (!receipt || typeof receipt !== "object") throw new Error("a receipt is not an object");
  const type = quantity(receipt.type);
  if (type > 0x7fn) throw new Error("a receipt's type is out of range");
  const status = quantity(receipt.status);
  if (status > 1n) throw new Error("a receipt's status is not 0 or 1");
  if (!Array.isArray(receipt.logs)) throw new Error("a receipt's logs are not a list");
  const logs = receipt.logs.map((log) => {
    if (!log || !Array.isArray(log.topics)) throw new Error("a log's topics are not a list");
    return rlpList([
      rlpString(fromHex(log.address, 20)),
      rlpList(log.topics.map((topic) => rlpString(fromHex(topic, 32)))),
      rlpString(fromHex(log.data)),
    ]);
  });
  const body = rlpList([
    rlpString(status === 1n ? Uint8Array.of(1) : new Uint8Array(0)),
    rlpString(intBytes(quantity(receipt.cumulativeGasUsed))),
    rlpString(fromHex(receipt.logsBloom, 256)),
    rlpList(logs),
  ]);
  return type === 0n ? body : concat([Uint8Array.of(Number(type)), body]);
}

// That refusal as it arrives over JSON-RPC: code -32000 and the node's
// words. It is told by its shape on the wire, not by the class of the error
// object, so a second copy of rpc.mjs (a bundle, a test) still matches.
export function isHeadMoved(err) {
  return Number(err?.code) === SERVER_ERROR && String(err?.message ?? "").includes(HEAD_MOVED);
}

// The window fee refusal (WINDOW_FEE_REFUSED) as it arrives over JSON-RPC,
// told by its shape on the wire in the same way.
export function isWindowFeeRefused(err) {
  return Number(err?.code) === SERVER_ERROR && String(err?.message ?? "").includes(WINDOW_FEE_REFUSED);
}

// The reveal cannot be made yet; the message says what it waits for.
// `from` is the first tip at which it can be. A Summon does not wait for
// that block in particular: every Summon waits the same SETTLE_DEPTH blocks
// first (settleFirst), which covers it.
export class WaitError extends Error {
  constructor(message, { from }) {
    super(message);
    this.from = from;
  }
}

// The plain line for a coin whose block, `height`, is not yet SETTLE_DEPTH
// deep. The wait is about reorganisations, not privacy.
export function settleWait(height) {
  return `the block that holds this coin, block ${height}, is not yet ${SETTLE_DEPTH} blocks deep; the Summon goes on by itself at block ${height + SETTLE_DEPTH}`;
}

// A transaction a block held is no longer in the chain: a reorganisation
// replaced that block. Nothing the transaction did stands, so the holder can
// send it again; a reveal or claim sent again spends the same coin marker as
// the one dropped, so at most one of them is ever executed.
export class DroppedError extends Error {
  constructor(block) {
    super(droppedMessage("transaction", block));
    this.block = block;
  }
}

export function droppedMessage(what, block) {
  return (
    `the chain was reorganised and block ${block} no longer holds the ${what}, nor does any other block: ` +
    `nothing it did stands. You can send it again`
  );
}

// Three distinct word positions (1 to 24), drawn without bias from the
// secure random source and returned in order.
export function pickGroups(random, total = KEY_WORDS, count = SAVE_CHECK_GROUPS) {
  const limit = 256 - (256 % total);
  const chosen = new Set();
  while (chosen.size < count) {
    for (const byte of random(16)) {
      if (byte >= limit) continue;
      chosen.add((byte % total) + 1);
      if (chosen.size === count) break;
    }
  }
  return [...chosen].sort((a, b) => a - b);
}

// The positions whose typed word does not match the key's, in any case. A
// word must be typed whole: a prefix or a near word is wrong.
export function wrongWords(words, positions, answers) {
  const list = normalWords(words).split(" ");
  return positions.filter((position, i) => String(answers[i] ?? "").trim().toLowerCase() !== list[position - 1]);
}

// Key words as the module reads them: lower case, single spaces.
export function normalWords(text) {
  return String(text).trim().toLowerCase().split(/\s+/).join(" ");
}

// A typed Phantom Key as the module is given it: words or digits with any
// run of white space (a line break of a pasted key included) made one
// space. Case, hyphens and the words themselves are left to the module's
// parse, which checks the key's check before anything is derived.
export function normalKey(text) {
  return String(text).trim().split(/\s+/).join(" ");
}

// The key's state from what restore found: no coin yet, a coin to claim,
// or nothing left unspent. The current coin is the unspent one appended
// last: in the latest coin tree index (`treeIndex`, 0 when not given), then
// at the highest position in it.
export function keyStatus(found) {
  if (found.length === 0) return { status: "not-found", current: null };
  const unspent = found
    .filter((coin) => !coin.spent)
    .sort((a, b) => (b.treeIndex ?? 0) - (a.treeIndex ?? 0) || b.position - a.position);
  if (unspent.length === 0) return { status: "claimed", current: null };
  return { status: "unclaimed", current: unspent[0] };
}

// Whether two coins restore found are the same coin: the same tree index,
// leaf position, number and amount.
function sameCoin(a, b) {
  return (
    (a.treeIndex ?? 0) === (b.treeIndex ?? 0) && a.position === b.position && a.number === b.number && a.amount === b.amount
  );
}

// Every leaf and note of coin tree `treeIndex` (0 unless given) as of
// `anchor` (a verified header), checked against the anchor's coin root: the
// tree the anchor's header holds. fetchTrees reads the full trees before it.
// `treeDepth` is the tree's levels (TREE_DEPTH, fewer only on a test node).
export async function fetchTree(rpc, prover, anchor, treeIndex = 0, { treeDepth = TREE_DEPTH } = {}) {
  const tree = await readTree(rpc, anchor, treeIndex);
  await checkTree(prover, treeDepth, { pageRoots: tree.pageRoots, leaves: tree.leaves, root: anchor.coinTreeRoot });
  return { count: tree.count, leaves: tree.leaves, records: tree.records, salts: tree.salts };
}

// Decode both a complete receipt tree and reused pages in exact append
// order. Copy the bytes so no worker input aliases the saved logs.
function packRecords(records, treeIndex, start, keepNotes) {
  const leaves = new Uint8Array(records.length * 32);
  const bytes = keepNotes ? new Uint8Array(records.length * (32 + NOTE_BYTES)) : null;
  const salts = [];
  records.forEach((record, i) => {
    if (record.treeIndex !== treeIndex || record.position !== start + i) throw new Error("coin receipts are out of order");
    leaves.set(record.leaf, i * 32);
    if (keepNotes) {
      bytes.set(record.leaf, i * (32 + NOTE_BYTES));
      bytes.set(record.note, i * (32 + NOTE_BYTES) + 32);
      salts.push(record.salt);
    }
  });
  return { leaves, records: bytes, salts };
}

// Coin tree `treeIndex` as of `anchor`, read but not yet checked against a
// root, in the node's shape: the page roots as an array, then every page in
// order as `{ kind, treeIndex, page, filled, entries: [{ leaf, note, salt? }] }`.
// `salt` is the 16-byte salt a commit published beside its leaf; the node
// leaves it out for a reveal's remainder. Every page but the last is full and the last holds 1 to 4,096
// leaves, and each page is the one asked for (its kind, tree index and page
// number), so no page is missing, repeated or out of order. Anything else, a
// salt that is not 16 bytes of hex among it, is refused, never guessed at.
// `salts` holds each leaf's salt or null. The notes and salts are checked
// against the block receipts by the scan (scanKey), not here.
// Confirmation checks the same formats but needs only the leaves.
async function readTree(rpc, anchor, treeIndex, keepNotes = true, reuse) {
  const anchorHash = toHex(anchor.hash);
  const index = toQuantity(treeIndex);
  const list = await rpc.call("ghost_getPageRoots", ["coin", index, anchorHash]);
  if (!Array.isArray(list)) throw new Error(`the endpoint's page roots${ofTree(treeIndex)} are not a list`);
  const pageRoots = list.map((root) => fromHex(root, 32));
  const leaves = [];
  const records = [];
  const salts = [];
  for (let p = 0; p < pageRoots.length; p += 1) {
    const which = `page ${p}${ofTree(treeIndex)}`;
    const prior = reuse?.(treeIndex, p, pageRoots[p]);
    if (prior) {
      if (p < pageRoots.length - 1 && prior.length !== PAGE_LEAVES) {
        throw new Error(`${which} from the endpoint is not a whole page`);
      }
      const packed = packRecords(prior, treeIndex, p * PAGE_LEAVES, keepNotes);
      leaves.push(packed.leaves);
      if (keepNotes) {
        records.push(packed.records);
        salts.push(...packed.salts);
      }
      continue;
    }
    const page = await rpc.call("ghost_getTreePage", ["coin", index, toQuantity(p), anchorHash]);
    const filled = Number(quantity(page?.filled));
    const whole = p === pageRoots.length - 1 ? filled >= 1 && filled <= PAGE_LEAVES : filled === PAGE_LEAVES;
    if (!whole || !Array.isArray(page.entries) || page.entries.length !== filled) {
      throw new Error(`${which} from the endpoint is not a whole page`);
    }
    if (page.kind !== "coin" || !sameQuantity(page.treeIndex, treeIndex) || !sameQuantity(page.page, p)) {
      throw new Error(`${which} from the endpoint is not the page asked for: a page is missing, repeated or out of order`);
    }
    const pageLeaves = new Uint8Array(filled * 32);
    const pageRecords = keepNotes ? new Uint8Array(filled * (32 + NOTE_BYTES)) : null;
    for (let i = 0; i < filled; i += 1) {
      const entry = page.entries[i];
      const leaf = fromHex(entry?.leaf, 32);
      pageLeaves.set(leaf, i * 32);
      if (keepNotes) {
        const at = i * (32 + NOTE_BYTES);
        pageRecords.set(leaf, at);
        pageRecords.set(fromHex(entry.note, NOTE_BYTES), at + 32);
      } else {
        checkedHex(entry.note, NOTE_BYTES);
      }
      const salt = entry.salt === undefined ? null : saltOf(entry.salt, which);
      if (keepNotes) salts.push(salt);
    }
    leaves.push(pageLeaves);
    if (keepNotes) records.push(pageRecords);
  }
  const flat = concat(leaves);
  const tree = { pageRoots: concat(pageRoots), count: flat.length / 32, leaves: flat };
  return keepNotes ? { ...tree, records: concat(records), salts } : tree;
}

// How an error names a tree past tree 0; tree 0 keeps its old words.
function ofTree(treeIndex) {
  return treeIndex === 0 ? "" : ` of coin tree ${treeIndex}`;
}

// Every coin tree as of `anchor` (a verified header), from tree 0 up to the
// anchor's own tree (spec 05, section 3 and section 8, RT-5), in order, each
// `{ treeIndex, root, count, leaves, records, salts }`. A tree holds
// `treeLeaves` leaves at most (LEAVES_PER_TREE). Tree k is read only once
// tree k - 1 is shown full and is not the anchor's tree, so no index past
// the anchor's tree is asked for:
//
// - A tree with fewer leaves than a full one is the anchor's: its page roots
//   and leaves must give the anchor's coin root.
// - A full tree is final. Its root, computed from its leaves and checked
//   against its page roots, is either the anchor's coin root (nothing has
//   gone into the next tree yet, and the read ends) or the tree's final
//   root, which must be the coin root of a header of the page's chain
//   (`headerWithRoot(root)`, true when one carries it) and differ from every
//   earlier tree's; the next tree is read after it.
//
// Anything else, a tree with more leaves than a tree holds, a full tree
// whose final root no header carries, a tree served twice, is refused. The
// roots are of trees of `treeDepth` levels (TREE_DEPTH unless a test node's
// trees are smaller), each holding at most 2^treeDepth leaves.
// With keepNotes false, records and salts are omitted from the returned trees.
export async function fetchTrees(rpc, prover, anchor, options) {
  return readAllTrees(rpc, prover, anchor, options);
}

async function readAllTrees(rpc, prover, anchor, options, reuse) {
  const { headerWithRoot, treeDepth = TREE_DEPTH, treeLeaves = 2 ** treeDepth, keepNotes = true } = options;
  checkDepth(treeDepth);
  if (!(treeLeaves >= 1 && treeLeaves <= 2 ** treeDepth)) throw new Error(`a tree of ${treeDepth} levels cannot hold ${treeLeaves} leaves`);
  const trees = [];
  for (let k = 0; ; k += 1) {
    const tree = await readTree(rpc, anchor, k, keepNotes, reuse);
    if (tree.count > treeLeaves) {
      throw new Error(`coin tree ${k} from the endpoint holds ${tree.count} leaves, more than a tree holds (${treeLeaves})`);
    }
    if (tree.count < treeLeaves) {
      await checkTree(prover, treeDepth, { pageRoots: tree.pageRoots, leaves: tree.leaves, root: anchor.coinTreeRoot });
      trees.push({ treeIndex: k, root: anchor.coinTreeRoot, ...tree });
      return trees;
    }
    const [root] = await prefixRootsOf(prover, treeDepth, tree.leaves, tree.count, tree.count);
    await checkTree(prover, treeDepth, { pageRoots: tree.pageRoots, leaves: tree.leaves, root });
    trees.push({ treeIndex: k, root, ...tree });
    if (toHex(root) === toHex(anchor.coinTreeRoot)) return trees;
    if (trees.slice(0, -1).some((earlier) => toHex(earlier.root) === toHex(root))) {
      throw new Error(`coin tree ${k} from the endpoint is a tree it served before`);
    }
    if (!(await headerWithRoot(root))) {
      throw new Error(`coin tree ${k} from the endpoint is full, but no header of the page's chain carries its final root`);
    }
  }
}

// Whether `text` is a hex quantity of value `n`.
function sameQuantity(text, n) {
  return typeof text === "string" && /^0x[0-9a-fA-F]+$/.test(text) && BigInt(text) === BigInt(n);
}

// The `salt` of an entry of a page (`which`, as an error names it): 16 bytes
// of hex, or the page is refused as malformed.
function saltOf(hex, which) {
  try {
    return fromHex(hex, SALT_BYTES);
  } catch {
    throw new Error(`${which} from the endpoint is malformed: a salt is not ${SALT_BYTES} bytes`);
  }
}

// A complete scan starts at a verified empty tree. The first header
// past this position is the actual block that added the leaf. A caller
// supplying only a recent window can still give the older prefix roots.
export function leafBlock({ rootHeaders: headers, rootCounts: counts, prefixRoots }, position) {
  const at = counts.findIndex((count) => count > position);
  if (at === -1) return null;
  if (at > 0 || !prefixRoots) return { height: headers[at].number, root: headers[at].coinTreeRoot, count: counts[at] };
  return { height: headers[0].number, root: prefixRoots[position + 1], count: position + 1 };
}

// The tree state to prove `coin` against (spec 02, section 8): the root of
// the settled block S, SETTLE_DEPTH below the tip, if the shared rule
// (tree_state.rs, through the worker) picks it, that is if S is at or above
// the coin's block, so S's tree holds the coin. No other commit is waited
// for: the plan says how many coins S's tree covers (`covers`), shown as
// information only. It sends no request: the scan fetched everything it
// reads.
//
// When the coin's block is not yet SETTLE_DEPTH deep, it throws a WaitError
// with the plain line settleWait and `from`, the tip at which it will be.
//
// A coin in a full earlier coin tree (its `treeIndex` below the tip's tree
// in `scan.trees`) is proven against that tree's final root, which every
// leaf of the tree shares and a header of the page's chain carries (spec 05,
// section 5, item 5, and section 13, item 4): no later root of the next tree
// holds it, and no wait applies. The rule is still asked once, as for a key
// with no coin (askRuleForDecoy), so the worker's work does not depend on the
// coin's tree.
export async function planReveal(prover, scan, coin, progress = () => {}) {
  const { chain, rootHeaders: headers, rootCounts: counts, settledAt } = scan;
  const trees = scan.trees ?? [scan.tree];
  const treeIndex = coin.treeIndex ?? 0;
  if (treeIndex < trees.length - 1) {
    progress("choosing the tree state");
    await askRuleForDecoy(prover, scan);
    const full = trees[treeIndex];
    return {
      root: full.root,
      ...(scan.stream ? { path: scan.stream.path } : { leaves: full.leaves }),
      fee: scan.fee,
      domain: chain.genesis.hash,
      height: full.finalHeight,
      covers: full.count,
    };
  }
  if (settledAt === null) {
    throw new WaitError(`no block is ${SETTLE_DEPTH} blocks deep yet; the Summon goes on by itself at block ${SETTLE_DEPTH}`, {
      from: SETTLE_DEPTH,
    });
  }
  progress("choosing the tree state");
  const settled = headers[settledAt];
  const leaf = scan.stream ? scan.stream.birth : leafBlock(scan, coin.position);
  if (!leaf) throw new Error("the coin is not in the tip's coin tree; refresh");
  scan.askedRule = true;
  const { chosen } = await prover.request("chooseTreeState", {
    tip: chain.tip.number,
    leafHeight: leaf.height,
    leafRoot: leaf.root,
    height: settled.number,
    root: settled.coinTreeRoot,
  });
  if (!chosen) throw new WaitError(settleWait(leaf.height), { from: leaf.height + SETTLE_DEPTH });
  return {
    root: settled.coinTreeRoot,
    ...(scan.stream ? { path: scan.stream.path } : { leaves: scan.settledLeaves }),
    fee: scan.fee,
    domain: chain.genesis.hash,
    height: settled.number,
    covers: counts[settledAt],
  };
}

// The rule asked once for a scan that proves a decoy, as it is asked for a
// coin, so the worker's work does not depend on what restore found.
async function askRuleForDecoy(prover, scan) {
  const { chain, rootHeaders: headers, settledAt } = scan;
  if (settledAt === null || scan.askedRule) return;
  scan.askedRule = true;
  const settled = headers[settledAt];
  await prover.request("chooseTreeState", {
    tip: chain.tip.number,
    leafHeight: headers[0].number,
    leafRoot: headers[0].coinTreeRoot,
    height: settled.number,
    root: settled.coinTreeRoot,
  });
}

// Data bytes of a commit log (tree index, position, leaf, `v`, note, salt:
// 468), of a version 1 reveal log (tree index, position, remainder, 156-byte
// note, recipient, out: 248) and of a version 2 reveal log (the same with
// the 380-byte note: 472). Both reveal logs have the one reveal topic; the
// length alone tells their versions apart.
const COMMIT_LOG_BYTES = 4 + 4 + 32 + 32 + NOTE_BYTES + SALT_BYTES;
const REVEAL_LOG_BYTES = 4 + 4 + 32 + REVEAL_NOTE_BYTES + 20 + 32;
const REVEAL_V2_LOG_BYTES = 4 + 4 + 32 + NOTE_BYTES + 20 + 32;
const POLICY_REVEAL_LOG_BYTES = 4 + 4 + 32 + NOTE_BYTES + 20 + 32 + 32;

// The coin tree logs of a block's receipts (eth_getBlockReceipts, each
// receipt already put through receiptBytes), in receipt and log order: the
// same address, topics and data the bytes the receipts root covers are made
// of, with whether the log's receipt succeeded.
function coinLogsOf(list) {
  const logs = [];
  for (const receipt of list) {
    const succeeded = quantity(receipt.status) === 1n;
    for (const log of receipt.logs) {
      if (toHex(fromHex(log.address, 20)) !== COIN_TREE_ACCOUNT) continue;
      logs.push({ succeeded, topics: log.topics.map((topic) => fromHex(topic, 32)), data: fromHex(log.data) });
    }
  }
  return logs;
}

// The leaf a coin tree log appended, `{ treeIndex, position, leaf, note,
// salt, marker, v }` (`note` 380 bytes, a reveal's zero-padded; `salt` null
// but for a commit, `marker` null but for a reveal, `v` the committed amount
// of a commit, null for a reveal), read exactly as client/src/receipts.rs
// reads it. `topics`
// are the hex first topics of a commit log (`commit`) and of a reveal log
// (`reveal`), the one topic of both reveal versions: a 248-byte reveal log
// is version 1, a 472-byte one version 2. A log that is not exactly one of
// them is refused.
export function coinRecord(log, topics) {
  if (!log.succeeded) throw new Error("a failed receipt has a coin tree log");
  const { data } = log;
  const first = log.topics.length > 0 ? toHex(log.topics[0]) : null;
  const head = () => {
    const view = new DataView(data.buffer, data.byteOffset, data.byteLength);
    return { treeIndex: view.getUint32(0), position: view.getUint32(4), leaf: data.slice(8, 40) };
  };
  if (first === topics.commit) {
    if (log.topics.length !== 1) throw new Error("a commit log does not have exactly one topic");
    if (data.length !== COMMIT_LOG_BYTES) throw new Error("a commit log's data is not its length");
    const salt = data.slice(COMMIT_LOG_BYTES - SALT_BYTES);
    const v = BigInt(toHex(data.slice(40, 72)));
    return { ...head(), note: data.slice(72, 72 + NOTE_BYTES), salt, marker: null, v };
  }
  if (first === topics.reveal) {
    if (log.topics.length !== 2) throw new Error("a reveal log does not have exactly two topics");
    if (data.length === REVEAL_V2_LOG_BYTES) {
      // The 380-byte remainder note of the version 2 reveal, as the tree stores it.
      return { ...head(), note: data.slice(40, 40 + NOTE_BYTES), salt: null, marker: log.topics[1], v: null };
    }
    if (data.length === REVEAL_LOG_BYTES) {
      // The 156-byte remainder note of a version 1 reveal, zero-padded to 380
      // as the tree stores it.
      const note = new Uint8Array(NOTE_BYTES);
      note.set(data.subarray(40, 40 + REVEAL_NOTE_BYTES));
      return { ...head(), note, salt: null, marker: log.topics[1], v: null };
    }
    throw new Error("a reveal log's data is not its length");
  }
  const policyRevealTopic =
    topics.policyReveal ??
    toHex(keccak256(concat([Uint8Array.of(POLICY_REVEAL_RECEIPT_TAG.length), new TextEncoder().encode(POLICY_REVEAL_RECEIPT_TAG)])));
  if (first === policyRevealTopic) {
    if (log.topics.length !== 2) throw new Error("a policy reveal log does not have exactly two topics");
    if (data.length !== POLICY_REVEAL_LOG_BYTES) throw new Error("a policy reveal log's data is not its length");
    return { ...head(), note: data.slice(40, 40 + NOTE_BYTES), salt: null, marker: log.topics[1], v: null };
  }
  throw new Error("a coin tree log's first topic is neither a commit nor a reveal");
}

// The spent markers the receipts of a scan's chain hold: the `marker` of
// every reveal record of the first `markerBlocks` of `blockRecords` (one list
// per block in chain order, coinRecord), in block and log order, 32 bytes
// each in one Uint8Array. Spec 05, section 8, "Marker status": a wallet takes
// marker status only from these, never from a list the endpoint serves.
export function heldMarkers(blockRecords, markerBlocks) {
  const markers = blockRecords
    .slice(0, markerBlocks)
    .flat()
    .filter((record) => record.marker)
    .map((record) => record.marker);
  return concat(markers);
}

// Checks every coin tree of a scan whose tree has rolled over (`trees`, as
// fetchTrees reads them, tree k at index k) and its spent markers against the
// coin tree records of the receipts of the page's chain from its start to the
// tip (`blockRecords`, one list per block in chain order, coinRecord), as the
// worker's receiptsCheck does for coin tree 0 (client/src/receipts.rs), with
// a tree of `treeLeaves` leaves:
//
// - every record appends right after the one before: the next position in
//   the same tree, or position 0 of the next tree once a tree holds
//   `treeLeaves`;
// - from `start` (`{ treeIndex, count }`, where the first block's coin root
//   is) on, the leaves, notes and salts of each tree are exactly those the
//   records appended to it, none missing, repeated, reordered or invented,
//   and no record is of a tree past those read. The leaves before `start`
//   no receipt of the chain covers, as for tree 0 from a pinned start;
// - the markers are exactly those of the reveal records of the first
//   `markerBlocks` blocks, in order: the whole list when the chain starts at
//   genesis (`fromGenesis`), its last ones otherwise.
//
// Any difference throws, naming the tree and position.
export function checkTreesAgainstReceipts({ trees, blockRecords, start, treeLeaves, markerBlocks, fromGenesis, markers }) {
  const records = blockRecords.flat();
  let last = null;
  for (const record of records) {
    const { treeIndex, position } = record;
    const next = last && (last.position + 1 < treeLeaves ? [last.treeIndex, last.position + 1] : [last.treeIndex + 1, 0]);
    if (position >= treeLeaves || (next && (next[0] !== treeIndex || next[1] !== position))) {
      throw new Error(`the record of coin tree ${treeIndex}, position ${position} is out of sequence`);
    }
    last = record;
  }
  const expected = trees.map((tree) => (tree.treeIndex === start.treeIndex ? start.count : 0));
  for (const { treeIndex, position, leaf, note, salt } of records) {
    if (treeIndex < start.treeIndex || (treeIndex === start.treeIndex && position < start.count)) continue;
    const where = `position ${position} of coin tree ${treeIndex}`;
    const tree = trees[treeIndex];
    if (!tree) throw new Error(`the receipts hold the leaf at ${where}, a tree past those read`);
    if (position !== expected[treeIndex]) {
      throw new Error(`the receipts hold ${where} where the tree holds position ${expected[treeIndex]}`);
    }
    if (position >= tree.count) throw new Error(`the leaf at ${where} is missing`);
    const at = position * (32 + NOTE_BYTES);
    if (toHex(tree.records.slice(at, at + 32)) !== toHex(leaf)) throw new Error(`the leaf at ${where} differs from its receipt`);
    if (toHex(tree.records.slice(at + 32, at + 32 + NOTE_BYTES)) !== toHex(note)) {
      throw new Error(`the note at ${where} differs from its receipt`);
    }
    const beside = tree.salts[position];
    if ((beside === null) !== (salt === null) || (salt !== null && toHex(beside) !== toHex(salt))) {
      throw new Error(`the salt at ${where} differs from its receipt`);
    }
    expected[treeIndex] += 1;
  }
  for (const tree of trees) {
    if (tree.treeIndex < start.treeIndex || expected[tree.treeIndex] === tree.count) continue;
    throw new Error(`the leaf at position ${expected[tree.treeIndex]} of coin tree ${tree.treeIndex} is not in the receipts`);
  }
  const held = [];
  const heldBytes = heldMarkers(blockRecords, markerBlocks);
  for (let i = 0; i < heldBytes.length; i += 32) held.push(toHex(heldBytes.slice(i, i + 32)));
  const listed = [];
  for (let i = 0; i < markers.length; i += 32) listed.push(toHex(markers.slice(i, i + 32)));
  if (!fromGenesis && listed.length < held.length) throw new Error(`spent marker ${listed.length} is missing`);
  const compared = fromGenesis ? listed : listed.slice(listed.length - held.length);
  const offset = listed.length - compared.length;
  for (let i = 0; i < compared.length; i += 1) {
    if (i >= held.length) throw new Error(`spent marker ${offset + i} is not in the receipts`);
    if (compared[i] !== held[i]) throw new Error(`spent marker ${offset + i} differs from its receipt`);
  }
  if (held.length > compared.length) throw new Error(`spent marker ${listed.length} is missing`);
}

// --- Coin trees of fewer levels, for a test node ---
//
// The release's coin tree has 32 levels (proofs/src/hash.rs, TREE_DEPTH),
// and the worker hashes only that depth. A test node whose trees are smaller
// so that a rollover is reachable (spec 05, RT-1 Part B: 14 levels, 16,384
// leaves) carries roots of its own depth in its headers, so for any other
// depth the page checks trees and computes prefix roots itself, with the
// same hash: an inner node at `level` is K("ghost/coin-tree-node/v1", level,
// left, right) and an empty leaf K("ghost/empty-leaf/v1"), K being
// Keccak-256 over the tag's length byte, the tag and the parts. A page is
// the subtree of height 12 under each page root whatever the depth, so a
// depth below 12 is refused.
export const TREE_DEPTH = 32;
const PAGE_LEVELS = 12;
// The worker proves a coin only against the root of a tree of TREE_DEPTH
// levels (lib.rs, ghost_prove), which no header of a test node of smaller
// trees carries, so a reveal there is refused before it is proved, as any
// reveal that cannot be made: nothing is proved.
//
// TEST_DEPTH_REVEAL: the one exception is a module built with the
// test-tree-depth feature, for the tests and scripts/recovery-blackout.sh
// only. Its worker answers `testDepthProver` with the depth it builds reveals
// for (14), and for a coin of a tree of that depth the flow asks it for
// `proveTestDepth`: the same reveal, with the stub proof the test node's
// verifier takes (spec 05, RT-8 Part B) in place of a STARK. The module the
// page ships has no such reveal, so there the refusal stands. A flow of
// TREE_DEPTH never asks for either.
export const SMALL_TREE_REVEAL =
  "this build proves a coin only against a coin tree of 32 levels; a test node of smaller trees needs a prover of that depth " +
  "(spec 05, RT-8 Part B)";

// Keccak-256 with the original padding (0x01 ... 0x80), over 64-bit lanes
// held as two 32-bit halves (low, high).
const KECCAK_ROUNDS = [
  "0x0000000000000001", "0x0000000000008082", "0x800000000000808a", "0x8000000080008000",
  "0x000000000000808b", "0x0000000080000001", "0x8000000080008081", "0x8000000000008009",
  "0x000000000000008a", "0x0000000000000088", "0x0000000080008009", "0x000000008000000a",
  "0x000000008000808b", "0x800000000000008b", "0x8000000000008089", "0x8000000000008003",
  "0x8000000000008002", "0x8000000000000080", "0x000000000000800a", "0x800000008000000a",
  "0x8000000080008081", "0x8000000000008080", "0x0000000080000001", "0x8000000080008008",
].map((hex) => [Number(BigInt(hex) & 0xffffffffn), Number(BigInt(hex) >> 32n)]);
// The rotation of lane x + 5y.
const KECCAK_ROTATIONS = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
const KECCAK_RATE = 136;

function keccakF(s) {
  const c = new Uint32Array(10);
  const b = new Uint32Array(50);
  for (const [roundLow, roundHigh] of KECCAK_ROUNDS) {
    for (let x = 0; x < 5; x += 1) {
      c[2 * x] = s[2 * x] ^ s[2 * x + 10] ^ s[2 * x + 20] ^ s[2 * x + 30] ^ s[2 * x + 40];
      c[2 * x + 1] = s[2 * x + 1] ^ s[2 * x + 11] ^ s[2 * x + 21] ^ s[2 * x + 31] ^ s[2 * x + 41];
    }
    for (let x = 0; x < 5; x += 1) {
      const l = (x + 4) % 5;
      const r = (x + 1) % 5;
      const low = c[2 * l] ^ ((c[2 * r] << 1) | (c[2 * r + 1] >>> 31));
      const high = c[2 * l + 1] ^ ((c[2 * r + 1] << 1) | (c[2 * r] >>> 31));
      for (let y = 0; y < 25; y += 5) {
        s[2 * (x + y)] ^= low;
        s[2 * (x + y) + 1] ^= high;
      }
    }
    // B[y][2x + 3y] is A[x][y] rotated.
    for (let x = 0; x < 5; x += 1) {
      for (let y = 0; y < 5; y += 1) {
        const i = x + 5 * y;
        const j = y + 5 * ((2 * x + 3 * y) % 5);
        const n = KECCAK_ROTATIONS[i];
        let low = s[2 * i];
        let high = s[2 * i + 1];
        if (n >= 32) [low, high] = [high, low];
        const m = n % 32;
        b[2 * j] = m === 0 ? low : (low << m) | (high >>> (32 - m));
        b[2 * j + 1] = m === 0 ? high : (high << m) | (low >>> (32 - m));
      }
    }
    for (let y = 0; y < 25; y += 5) {
      for (let x = 0; x < 5; x += 1) {
        const i = x + y;
        const i1 = ((x + 1) % 5) + y;
        const i2 = ((x + 2) % 5) + y;
        s[2 * i] = b[2 * i] ^ (~b[2 * i1] & b[2 * i2]);
        s[2 * i + 1] = b[2 * i + 1] ^ (~b[2 * i1 + 1] & b[2 * i2 + 1]);
      }
    }
    s[0] ^= roundLow;
    s[1] ^= roundHigh;
  }
}

export function keccak256(msg) {
  const padded = new Uint8Array((Math.floor(msg.length / KECCAK_RATE) + 1) * KECCAK_RATE);
  padded.set(msg);
  padded[msg.length] ^= 0x01;
  padded[padded.length - 1] ^= 0x80;
  const view = new DataView(padded.buffer);
  const s = new Uint32Array(50);
  for (let at = 0; at < padded.length; at += KECCAK_RATE) {
    for (let i = 0; i < KECCAK_RATE / 4; i += 1) s[i] ^= view.getUint32(at + 4 * i, true);
    keccakF(s);
  }
  const out = new Uint8Array(32);
  const outView = new DataView(out.buffer);
  for (let i = 0; i < 8; i += 1) outView.setUint32(4 * i, s[i], true);
  return out;
}

const tagBytes = (tag) => concat([Uint8Array.of(tag.length), new TextEncoder().encode(tag)]);
const NODE_TAG = tagBytes("ghost/coin-tree-node/v1");
const treeNode = (level, left, right) => keccak256(concat([NODE_TAG, Uint8Array.of(level), left, right]));

// Z_0 to Z_depth: the empty subtree of each height.
const zerosCache = new Map();
function zerosOf(depth) {
  if (!zerosCache.has(depth)) {
    const z = [keccak256(tagBytes("ghost/empty-leaf/v1"))];
    for (let level = 0; level < depth; level += 1) z.push(treeNode(level, z[level], z[level]));
    zerosCache.set(depth, z);
  }
  return zerosCache.get(depth);
}

// The nodes of height `to` above `nodes` of height `from`, filled to the
// right with empty subtrees.
function climb(nodes, from, to, z) {
  let list = nodes;
  for (let level = from; level < to; level += 1) {
    const next = [];
    for (let i = 0; i < list.length; i += 2) next.push(treeNode(level, list[i], list[i + 1] ?? z[level]));
    list = next;
  }
  return list;
}

const split32 = (bytes) => Array.from({ length: bytes.length / 32 }, (_, i) => bytes.slice(32 * i, 32 * i + 32));

function checkDepth(depth) {
  if (!Number.isInteger(depth) || depth < PAGE_LEVELS || depth > TREE_DEPTH) {
    throw new Error(`a coin tree of ${depth} levels is not supported: from ${PAGE_LEVELS} to ${TREE_DEPTH}`);
  }
}

// The root of a coin tree of `depth` levels holding exactly `leaves`
// (32 bytes each, concatenated) from position 0, and its page roots.
export function treeRootsAt(depth, leaves) {
  checkDepth(depth);
  const z = zerosOf(depth);
  const pageRoots = climb(split32(leaves), 0, PAGE_LEVELS, z);
  return { root: climb(pageRoots, PAGE_LEVELS, depth, z)[0] ?? z[depth], pageRoots };
}

// The worker's tree check (lib.rs, ghost_tree_check) for a tree of `depth`
// levels, in its words: the page roots must be those of the leaves, and
// give `root`.
export function treeCheckAt(depth, { pageRoots, leaves, root }) {
  checkDepth(depth);
  const z = zerosOf(depth);
  const listed = split32(pageRoots);
  const count = leaves.length / 32;
  if (Math.ceil(count / PAGE_LEAVES) !== listed.length) {
    throw new Error(`${count} leaves do not fill the ${listed.length} pages of the page-root list`);
  }
  const computed = climb(split32(leaves), 0, PAGE_LEVELS, z);
  const page = computed.findIndex((r, i) => toHex(r) !== toHex(listed[i]));
  if (page !== -1) throw new Error(`page ${page} does not match its page root`);
  const top = climb(listed, PAGE_LEVELS, depth, z)[0] ?? z[depth];
  if (toHex(top) !== toHex(root)) throw new Error("the page-root list does not give the header's coin root");
}

// The same incremental scan as CoinPrefixes, for small test trees.
// A full tree keeps its root at level `depth`.
function coinPrefixReader(depth, leaves) {
  checkDepth(depth);
  const z = zerosOf(depth);
  const branch = new Array(depth + 1);
  let filled = 0;
  return (count) => {
    if (!Number.isInteger(count) || count < filled || count > leaves.length / 32 || count > 2 ** depth) {
      throw new Error("the prefix range is outside the leaves");
    }
    while (filled < count) {
      let node = leaves.subarray(32 * filled, 32 * (filled + 1));
      filled += 1;
      for (let level = 0, size = filled; level <= depth; level += 1, size = Math.floor(size / 2)) {
        if (size % 2 === 1 || level === depth) {
          branch[level] = node;
          break;
        }
        node = treeNode(level, branch[level], node);
      }
    }
    if (count === 2 ** depth) return branch[depth];
    let node = z[0];
    for (let level = 0, size = count; level < depth; level += 1, size = Math.floor(size / 2)) {
      node = size % 2 === 1 ? treeNode(level, branch[level], node) : treeNode(level, node, z[level]);
    }
    return node;
  };
}

export function prefixRootsAt(depth, leaves, from, to) {
  const rootAt = coinPrefixReader(depth, leaves);
  if (from > to || to > leaves.length / 32 || to > 2 ** depth) throw new Error("the prefix range is outside the leaves");
  const roots = [];
  for (let count = from; count <= to; count += 1) roots.push(rootAt(count));
  return roots;
}

// Every checked coin log appends one leaf. A block cannot append across a
// tree boundary (spec 05, section 3). Only an append changes a root, so
// compare quiet headers directly and fold each distinct count just once.
// A checked pristine checkpoint has the same starting count as genesis.
export async function checkCoinBlockRoots(prover, trees, blocks, appends, { treeDepth, treeLeaves, startHeight = 0 }) {
  if (!blocks.length || blocks.length !== appends.length || appends[0] !== 0) {
    throw new Error("the coin tree must start empty at genesis");
  }
  const changes = trees.map(() => []);
  const places = [];
  let treeIndex = 0;
  let count = 0;
  for (let i = 0; i < blocks.length; i += 1) {
    const added = appends[i];
    if (blocks[i].number !== startHeight + i || blocks[i].coinTreeRoot.length !== 32 || !Number.isInteger(added) || added < 0) {
      throw new Error(`invalid coin tree boundary at block ${startHeight + i}`);
    }
    if (i > 0 && added === 0) {
      if (!equalBytes(blocks[i].coinTreeRoot, blocks[i - 1].coinTreeRoot)) {
        throw new Error(`block ${startHeight + i} changed the coin root without appending a leaf`);
      }
      places.push(places[i - 1]);
      continue;
    }
    if (count === treeLeaves) {
      treeIndex += 1;
      count = 0;
    }
    count += added;
    if (!trees[treeIndex] || count > treeLeaves || count > trees[treeIndex].count) {
      throw new Error(`block ${startHeight + i} appended beyond coin tree ${treeIndex}`);
    }
    places.push({ treeIndex, count });
    changes[treeIndex].push(i);
  }

  for (const tree of trees) {
    const heights = changes[tree.treeIndex];
    if (!heights.length || places[heights.at(-1)].count !== tree.count) {
      throw new Error(`the receipts do not account for every leaf of coin tree ${tree.treeIndex}`);
    }
    if (treeDepth === TREE_DEPTH) {
      // One packed count and root per boundary. No array of per-leaf
      // roots travels back from the worker.
      const boundaries = new Uint8Array(36 * heights.length);
      const view = new DataView(boundaries.buffer);
      heights.forEach((height, i) => {
        const { count } = places[height];
        if (count > 0xffffffff) throw new Error("the coin tree exceeds the worker's input size");
        view.setUint32(36 * i, count);
        boundaries.set(blocks[height].coinTreeRoot, 36 * i + 4);
      });
      await prover.request("checkCoinPrefixes", { leaves: tree.leaves, boundaries });
    } else {
      const rootAt = coinPrefixReader(treeDepth, tree.leaves);
      for (const height of heights) {
        if (!equalBytes(rootAt(places[height].count), blocks[height].coinTreeRoot)) {
          throw new Error(`the coin root differs from the header of block ${startHeight + height}`);
        }
      }
    }
  }
  return places;
}

// The tree check and the prefix roots of a tree of `depth` levels: the
// worker's for the release's 32, the page's own for a test node's.
async function checkTree(prover, depth, args) {
  if (depth === TREE_DEPTH) await prover.request("treeCheck", args);
  else treeCheckAt(depth, args);
}

async function prefixRootsOf(prover, depth, leaves, from, to) {
  if (depth === TREE_DEPTH) return (await prover.request("prefixRoots", { leaves, from, to })).roots;
  return prefixRootsAt(depth, leaves, from, to);
}

// The counts on either side of one block in a checked tree. Search newest
// first. When the parent ends the preceding tree, the first count is zero.
// A root missing from this tree is distinct from its empty prefix.
export async function coinInterval(prover, trees, parent, block, treeDepth = TREE_DEPTH) {
  for (let t = trees.length - 1; t >= 0; t -= 1) {
    const tree = trees[t];
    const started = t > 0 && equalBytes(parent, trees[t - 1].root);
    let before = null;
    let after = null;
    if (treeDepth === TREE_DEPTH) {
      // At rollover only the new root needs locating in this tree.
      const args = { leaves: tree.leaves, parent: started ? block : parent, block };
      ({ before, after } = await prover.request("coinPrefixCounts", args));
    } else {
      const rootAt = coinPrefixReader(treeDepth, tree.leaves);
      for (let count = 0; count <= tree.count; count += 1) {
        const root = rootAt(count);
        if (equalBytes(parent, root)) before = count;
        if (equalBytes(block, root)) after = count;
      }
    }
    if (after === null) continue;
    if (started) before = 0;
    return before === null ? null : { tree, before, after };
  }
  return null;
}

// Search only the positions covered by the checked block. The same
// commitment may occur in another block.
function findLeaf(leaves, commitment, before, after) {
  for (let position = before; position < after; position += 1) {
    if (equalBytes(leaves.subarray(position * 32, position * 32 + 32), commitment)) return position;
  }
  return -1;
}

function frameView(frame) {
  return new DataView(frame.buffer, frame.byteOffset, frame.byteLength);
}

// Do not associate an answer with a different block even transiently.
// Only these verified bytes may be cached, before the key is in use.
function checkFrame(frame, block) {
  if (!(frame instanceof Uint8Array) || frame.length < FRAME_HEADER ||
      frame.length !== FRAME_HEADER + FRAME_RECORD * frameView(frame).getUint32(FRAME_HEADER - 4) ||
      frameView(frame).getBigUint64(0) !== BigInt(block.number) || !equalBytes(frame.subarray(8, 40), block.hash) ||
      !equalBytes(frame.subarray(40, 72), block.parentHash) || !equalBytes(frame.subarray(72, 104), block.coinTreeRoot) ||
      !equalBytes(frame.subarray(104, 136), block.coinMarkerRoot)) {
    throw new Error(`the checked coin frame differs from block ${block.number}`);
  }
}

// The batch a coin was opened in must itself contain its birth record.
// Check every result, including the highest-numbered one. The worker
// authenticated and opened the note from this exact frame, with its salt.
function* checkedBirths(frames, coins) {
  let next = 0;
  for (const frame of frames) {
    if (next === coins.length) break;
    const view = frameView(frame);
    const count = view.getUint32(FRAME_HEADER - 4);
    if (!count) continue;
    const treeIndex = view.getUint32(FRAME_HEADER);
    const first = view.getUint32(FRAME_HEADER + 4);
    while (next < coins.length) {
      const coin = coins[next];
      if (coin.treeIndex !== treeIndex || coin.position >= first + count) break;
      const at = FRAME_HEADER + (coin.position - first) * FRAME_RECORD;
      const salt = at + FRAME_SALT;
      // Only a commit publishes the salt alongside the leaf. The
      // remainder's salt comes from its authenticated note alone.
      if (!Number.isInteger(coin.position) || coin.position < first ||
          view.getUint32(at) !== treeIndex || view.getUint32(at + 4) !== coin.position ||
          !equalBytes(frame.subarray(at + 8, at + 40), coin.commitment) ||
          !(coin.salt instanceof Uint8Array) || coin.salt.length !== SALT_BYTES || frame[salt] > 1 ||
          (frame[salt] === 1 && !equalBytes(frame.subarray(salt + 1, salt + 1 + SALT_BYTES), coin.salt))) {
        throw new Error("a recovered coin differs from its receipt");
      }
      yield { coin, height: Number(view.getBigUint64(0)), root: frame.slice(72, 104) };
      next += 1;
    }
  }
  if (next !== coins.length) throw new Error("a recovered coin is missing from its block receipts");
}

// A block header as the endpoint's JSON gives it (or as the page saved it):
// its fields, its 23-field RLP (spec 05, section 10), the hash it claims,
// and its record, the fields of HEADER_FIELDS and the hash only, which is
// all the page saves of a header. Throws on a missing or malformed field.
function parseHeader(raw) {
  const { values, rlp } = readHeader(raw);
  const header = {
    number: Number(values.number),
    hash: fromHex(raw.hash, 32),
    parentHash: values.parentHash,
    baseFee: values.baseFeePerGas,
    gasUsed: values.gasUsed,
    gasLimit: values.gasLimit,
    coinTreeRoot: values.coinTreeRoot,
    receiptsRoot: values.receiptsRoot,
    coinMarkerRoot: values.coinMarkerRoot,
    timestamp: values.timestamp,
    difficulty: values.difficulty,
  };
  const record = { hash: toHex(header.hash) };
  for (const [name] of HEADER_FIELDS) record[name] = String(raw[name]);
  return { header, rlp, record };
}

export function createFlow({
  prover,
  fetch = globalThis.fetch,
  random = (n) => crypto.getRandomValues(new Uint8Array(n)),
  sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms)),
  now = () => Date.now(),
  pollMs = 3000,
  maxPolls = 600,
  resendMs = RESEND_MS,
  headMovedMs = HEAD_MOVED_MS,
  headMovedProofs = HEAD_MOVED_PROOFS,
  endpoint = DEFAULT_ENDPOINT,
  commitEntry = DEFAULT_COMMIT_ENTRY,
  maxCommitFee = MAX_COMMIT_FEE,
  maxRevealFee = MAX_REVEAL_FEE,
  // The networks whose header chain the app can check (header.mjs), or a
  // promise of them.
  networks = NETWORKS,
  // True on the page: the networks are then `networks` with the deploy's
  // pin.json in place when it is newer (header.mjs, loadNetworks).
  servedPin = false,
  // More headers than this to seal-check and the sync reports its progress.
  sealCheckBound = SEAL_CHECK_BOUND,
  // The page's clock in Unix seconds, against which a header's timestamp
  // may run at most the network's future drift ahead.
  clock = () => Math.floor(Date.now() / 1000),
  // Where the headers this page checked are kept between sessions
  // (header-store.mjs, IndexedDB in the page): { load(key), save(key,
  // entries), clear(key) }, async, or null for none. Public header fields
  // only; a store that fails or holds a header that does not re-link only
  // costs the full check.
  headerStore = null,
  // Levels of a coin tree (TREE_DEPTH; fewer only for a test node, whose
  // headers carry roots of that depth) and the leaves one holds
  // (LEAVES_PER_TREE, 2^treeDepth; fewer only for a test node).
  treeDepth = TREE_DEPTH,
  treeLeaves = 2 ** treeDepth,
  onChange = () => {},
} = {}) {
  if (servedPin) networks = loadNetworks({ fetch, networks });
  checkDepth(treeDepth);
  if (!(treeLeaves >= 1 && treeLeaves <= 2 ** treeDepth)) throw new Error(`a tree of ${treeDepth} levels cannot hold ${treeLeaves} leaves`);
  let rpc = createRpc(endpoint, { fetch });
  // The connected wallet's connector, never in `state`.
  let connector = null;
  // The connector whose window waits on the user's approval (connect, or a
  // Vanish's commit), while one does; `state.walletAsking` says so.
  let asking = null;
  // The page's header chain, held in the worker: the network it is of, the
  // endpoint it was last read from, its start height, every header the
  // worker adopted, by hash, and the hashes of the blocks whose receipts the
  // worker checked and keeps. Another network or worker starts it again.
  let headerChain = null;
  let preparation = null;
  // One private, in-memory snapshot for the open key only. Never part
  // of page state, the header store, a public request or a worker cache.
  let previousScan = null;
  // A replacement worker has neither the active nor the prepared chain.
  // Invalidate before reuse, keeping the failed run's context for its error handling.
  let generation = prover?.generation;
  function invalidateLostChain() {
    if (generation === prover?.generation) return;
    generation = prover?.generation;
    headerChain = null;
    previousScan = null;
    stopPreparation();
  }

  // The records of the transactions this page sent that a block held: its
  // Vanish commits, reveals and claims, each kept up to date by its recheck
  // (a reorganisation can make one dropped). settleFirst waits on them.
  const ownSent = [];
  // The blocks each coin's own receipts are asked for with (receipts-at.mjs):
  // its block and decoys drawn once per coin, so a repeat scan asks the same
  // ones. Block numbers only, kept in memory for the page session.
  const blockSets = createBlockSets({ random });
  const state = {
    endpoint: rpc.url,
    commitEntry,
    // Why the endpoint's chain is refused, while it is: no confirmation is
    // shown from it.
    chainRefused: null,
    // The connected wallet: null, or { id, name, address, balance }.
    wallet: null,
    // True while the wallet waits on the user's approval: the page shows its
    // Show wallet button then.
    walletAsking: false,
    // The addresses this page sent a Vanish commit from in this session,
    // lower case: a Summon paid to one of them puts the same address on both
    // sides. Kept in memory only.
    vanishedFrom: [],
    busy: null,
    progress: null,
    error: null,
    vanish: null,
    summon: null,
  };

  const emit = () => onChange(state);
  // Header and tree reads occur both before proving and after receiving a
  // receipt. Keep the distinction until this run clears its progress.
  const progress = (stage, checkingPayment = state.progress?.checkingPayment) => {
    state.progress = { stage, since: now() };
    if (checkingPayment) state.progress.checkingPayment = true;
    emit();
  };

  async function run(label, task) {
    if (state.busy) throw new Error(`wait until "${state.busy}" is done`);
    invalidateLostChain();
    state.busy = label;
    state.error = null;
    emit();
    try {
      return await task();
    } catch (err) {
      previousScan = null;
      state.error = err.message;
      if (err instanceof ChainRefused) {
        state.chainRefused = err.message;
        withdrawPublicInclusions();
        if (headerChain?.network.coinProofs && state.summon) refuseBalance(state.summon, err);
      }
      throw err;
    } finally {
      state.busy = null;
      state.progress = null;
      emit();
    }
  }

  // --- The chain, from the endpoint ---

  // Block `number` as the endpoint returns it: its fields, its 23-field RLP
  // (spec 05, section 10) and the hash it claims. Nothing here is trusted
  // yet: the worker's chain checks the hash, the difficulty and the seal.
  // `number` "latest" is the endpoint's tip, whatever its number.
  async function fetchHeader(number, source = rpc) {
    const raw = await source.call("eth_getBlockByNumber", [number === "latest" ? "latest" : toQuantity(number), false], HEADER_LIMIT);
    return parseRequestedHeader(raw, number);
  }

  function parseRequestedHeader(raw, number) {
    if (!raw) throw new Error(`the endpoint has no block ${number}`);
    const { header, rlp, record } = parseHeader(raw);
    if (number !== "latest" && header.number !== number) throw new Error(`the endpoint returned block ${header.number} for ${number}`);
    return { header, rlp, record };
  }

  const notTheHash = (number) => new Error(`the endpoint's header of block ${number} does not hash to the block hash it returned`);

  // The page's header chain for network `chainId`, started from this
  // build's start for it the first time: the start header is fetched from
  // the endpoint and kept only if its hash is the pinned one (genesis on a
  // network with no pin). A network with no entry is refused.
  async function chainFor(chainId, preparing = null) {
    invalidateLostChain();
    if (preparing) preparing.check();
    else stopPreparation();
    if (headerChain && headerChain.chainId === chainId) {
      headerChain.endpoint = rpc.url;
      return headerChain;
    }
    const network = networkOf(await networks, chainId);
    if (!network) throw new ChainRefused(noPinMessage(chainId));
    const { pin } = network;
    const height = pin ? pin.height : 0;
    if (network.coinProofs && (!pin || !Number.isSafeInteger(height) || height <= 0)) {
      throw new ChainRefused(RELOAD_PIN);
    }
    const startHash = String(pin ? pin.hash : network.genesisHash).toLowerCase();
    const { header, rlp } = await fetchHeader(height, preparing?.reader);
    if (toHex(header.hash) !== startHash) {
      throw powFailed(`its block ${height} is not the start this build pins for network ${chainId}`);
    }
    if (network.coinProofs) checkStart(header, network, clock());
    const start = pin
      ? {
          header: rlp,
          height,
          totalWork: BigInt(pin.totalWork),
          genesisTimestamp: network.genesisTimestamp,
          keyBlocks: pin.keyBlocks.map(([h, hash]) => [h, fromHex(hash, 32)]),
        }
      : { header: rlp };
    const startChain = async () => {
      const workerGeneration = prover?.generation;
      let started;
      try {
        started = await prover.request("chainStart", { params: network.params, start });
      } catch (err) {
        // A worker that did not answer says nothing of the chain.
        if (isWorkerTimeout(err)) throw err;
        throw powFailed(err.message);
      }
      if (toHex(started.startHash) !== startHash) throw notTheHash(height);
      return {
        chainId,
        network,
        endpoint: rpc.url,
        startHeight: height,
        startHeader: header,
        known: new Map([[startHash, { ...header, rlpHex: toHex(rlp) }]]),
        prePinHeaders: null,
        // Immutable public frames by block hash for production recovery.
        // Test-sized trees and page-based networks use the original logs.
        stream: network.coinProofs && treeDepth === TREE_DEPTH && treeLeaves === LEAVES_PER_TREE,
        receipts: new Map(),
        // The page's header store: its entry for this chain and start, the
        // record of each header adopted (what a save writes), and the hash
        // the store holds at each height.
        storeKey: `${chainId}:${startHash}`,
        records: new Map(),
        saved: new Map(),
        coverSaved: false,
        workerGeneration,
        reconcileDone: true,
      };
    };
    // A speculative cold start owns no visible or persisted chain. A
    // cancelled read must never reset a worker the foreground now owns.
    if (preparing) {
      preparing.check();
      return startChain();
    }
    let hc = await startChain();
    if (headerStore && !(await loadSaved(hc))) {
      // The entry is dropped and the chain started again: the headers are
      // then all checked from the start, seals included.
      try {
        await headerStore.clear(hc.storeKey);
      } catch {
        // Storage that fails is storage the page does without.
      }
      hc = await startChain();
    }
    // The worker can stop even while storage is returning an empty entry.
    if (hc.workerGeneration !== prover?.generation) hc = await startChain();
    generation = hc.workerGeneration;
    previousScan = null;
    headerChain = hc;
    return headerChain;
  }

  // The headers this page saved of `hc`'s chain and start in an earlier
  // session, added to the worker's chain with every check but the seal
  // (lib.rs, ghost_chain_add_saved): they must run from the height after
  // the start, one per height, each the parent of the next, from the start's
  // hash, and pass every other check of ghost_chain_add again, the
  // difficulty and so the total work included. True when there are none or
  // all are adopted; false when the store fails or any is refused, and the
  // caller discards the entry. The headers above the saved tip are then
  // read and checked in full by syncTip.
  async function loadSaved(hc) {
    let entries;
    try {
      entries = await headerStore.load(hc.storeKey);
    } catch {
      return false;
    }
    if (entries == null) return true;
    if (!Array.isArray(entries) || (hc.network.coinProofs && entries.length > CHECKPOINT_WINDOW)) return false;
    const read = [];
    try {
      for (const [i, entry] of entries.entries()) {
        const parsed = parseHeader(entry);
        if (parsed.header.number !== hc.startHeight + 1 + i) return false;
        read.push(parsed);
      }
    } catch {
      return false;
    }
    for (let i = 0; i < read.length; i += CHAIN_BATCH) {
      const part = read.slice(i, i + CHAIN_BATCH);
      let added;
      try {
        added = await prover.request("chainAddSaved", {
          now: clock(),
          headers: part.map(({ header, rlp }) => ({ hash: header.hash, rlp })),
        });
      } catch {
        return false;
      }
      if (added.refused || added.adopted !== part.length) return false;
      for (const { header, rlp, record } of part) {
        hc.known.set(record.hash, { ...header, rlpHex: toHex(rlp) });
        hc.records.set(record.hash, record);
        hc.saved.set(header.number, record.hash);
      }
    }
    hc.lastTip = hc.startHeight + read.length;
    hc.coverSaved = read.length > 0;
    return true;
  }

  // Saves the headers of the page's best chain, up to its tip `best`, that
  // the store does not hold at their height yet: those newly adopted, and
  // after a reorganisation every height that changed. The store drops what
  // it held above the last one. A failed save is ignored: the next one
  // writes from the last height it holds.
  async function saveAdopted(hc, best) {
    if (!headerStore) return;
    const newer = [];
    for (let id = toHex(best.hash); ; ) {
      const held = hc.known.get(id);
      if (!held || held.number <= hc.startHeight || hc.saved.get(held.number) === id) break;
      const record = hc.records.get(id);
      if (!record) return;
      newer.unshift({ number: held.number, record });
      id = toHex(held.parentHash);
    }
    if (newer.length === 0) return;
    try {
      await headerStore.save(hc.storeKey, newer.map(({ record }) => record));
    } catch {
      return;
    }
    const top = newer.at(-1).number;
    for (const number of hc.saved.keys()) if (number > top) hc.saved.delete(number);
    for (const { number, record } of newer) hc.saved.set(number, record.hash);
  }

  // The chain of the current endpoint; its chain identifier is asked once
  // per endpoint.
  async function currentChain() {
    invalidateLostChain();
    if (headerChain && headerChain.endpoint === rpc.url) return headerChain;
    return chainFor(quantity(await rpc.call("eth_chainId")));
  }

  // No fallbacks here. A request can never count twice by moving to
  // the other source. Send only a network check and public block reads,
  // including when a user chose a local node for their wallet requests.
  async function agreeOnTip(hc, tip) {
    const top = tip.number;
    const started = clock();
    const sources = PUBLIC_ENDPOINTS;
    if (sources.length < 2 || new Set(sources.map((url) => new URL(url).origin)).size !== sources.length) {
      throw new ChainRefused("two distinct confirmation sources are required");
    }
    const refused = () => new ChainRefused("the public nodes cannot confirm the same recent block; try again shortly");
    const paths = await Promise.all(sources.map(async (url) => {
      const peer = createRpc(url, { fetch, timeoutMs: SOURCE_TIMEOUT });
      const read = async (number) => {
        const tag = number === "latest" ? number : toQuantity(number);
        const raw = await peer.call("eth_getBlockByNumber", [tag, false], HEADER_LIMIT);
        const { header, rlp } = parseRequestedHeader(raw, number);
        if (!Number.isSafeInteger(header.number) || !equalBytes(keccak256(rlp), header.hash)) throw refused();
        return header;
      };
      try {
        const [id, latest] = await Promise.all([peer.call("eth_chainId", [], 4096), read("latest")]);
        if (quantity(id) !== hc.chainId) throw refused();
        let head = latest;
        // Give a newly announced block a short propagation allowance.
        if (head.number === top - 1) {
          await sleep(800);
          head = await read("latest");
        }
        if (head.number < top || head.number > top + MAX_SOURCE_LEAD) throw refused();
        if (head.number === top) {
          if (!equalBytes(head.hash, tip.hash)) throw refused();
          return [];
        }
        // Fetch at most one intermediate header. Compare every parent
        // link and every overlapping height after both reads finish.
        if (head.number === top + 1) return [head];
        return [await read(top + 1), head];
      } catch {
        throw refused();
      }
    }));
    if (!coherentHeads(tip, paths, started, clock(), hc.network.params.futureDrift)) throw refused();
  }

  // The endpoint's tip, adopted through the page's header chain. The
  // endpoint's headers are read from its tip down to the first one the
  // chain holds, then added to the chain from there up: each is adopted
  // only if it hashes to the hash returned with it, follows a header the
  // chain holds, carries the difficulty the schedule requires and has a
  // valid seal (lib.rs, ghost_chain_add). The tip must then be on the chain
  // with the most work the page has seen; on a lighter branch it is refused
  // and the heavier chain kept. A reorganisation is followed as soon as the
  // endpoint's tip is on the heavier branch. Which blocks are asked for
  // depends on the tip and on what the chain already holds, never on a key.
  // Headers saved by an earlier session (loadSaved) are held already, so
  // only those above the saved tip are read and sealed-checked; the newly
  // adopted ones are saved after (saveAdopted).
  async function syncTip(hc = null, resamples = 0) {
    hc ??= await currentChain();
    const sampledAt = clock();
    const top = Number(quantity(await rpc.call("eth_blockNumber")));
    if (top < hc.startHeight) {
      throw powFailed(`its tip, block ${top}, is below the start this build pins, block ${hc.startHeight}`);
    }
    if (!Number.isSafeInteger(top)) throw powFailed("the endpoint's height is out of range");
    if (hc.network.coinProofs) {
      checkStart(hc.startHeader, hc.network, clock());
      if (top - hc.startHeight > CHECKPOINT_WINDOW) throw new ChainRefused(RELOAD_PIN);
    }
    // Sample the public heads before the bulk transfer. A cold download
    // alone can take several blocks. Check the exact same RLP in the
    // worker and resample once caught up if this observation has aged.
    const coverSaved = Boolean(hc.coverSaved);
    const selected = hc.network.coinProofs ? await fetchHeader(top) : null;
    if (selected && top > (coverSaved ? hc.startHeight : (hc.lastTip ?? hc.startHeight)) + 1) {
      await agreeOnTip(hc, selected.header);
    }
    const pending = [];
    let tipHash = null;
    let linked = false;
    let batch = [];
    for (let n = top; ; n -= 1) {
      // Read missing public heights in bounded groups. On refresh start
      // above the last known tip. On the first sync after loading saved
      // headers from persistent storage, read down to startHeight + 1 so
      // the requested range matches a cold session without revealing the
      // prior session's tip height, while still skipping seal checks for
      // already-verified saved headers. A fork can need another range below it.
      if (!batch.length && selected && n < top && n > hc.startHeight) {
        const last = coverSaved ? hc.startHeight : (hc.lastTip ?? hc.startHeight);
        const from = Math.max(hc.startHeight + 1, n - HEADER_BATCH + 1, n > last ? last + 1 : n);
        if (from < n) batch = await rpc.historicalHeaders(from, n - from + 1);
      }
      const fetched = n === top && selected ? selected :
        batch.length ? parseRequestedHeader(batch.pop(), n) : await fetchHeader(n);
      const id = toHex(fetched.header.hash);
      tipHash ??= id;
      const held = hc.known.get(id);
      if (held) {
        if (held.rlpHex !== toHex(fetched.rlp)) throw notTheHash(n);
        linked = true;
        if (!coverSaved || n <= hc.startHeight) break;
        continue;
      }
      if (linked) {
        if (n <= hc.startHeight) throw powFailed(`its block ${n} does not descend from the start this build pins`);
        continue;
      }
      if (n <= hc.startHeight) throw powFailed(`its block ${n} does not descend from the start this build pins`);
      if (pending.length > 0 && toHex(pending[0].header.parentHash) !== id) {
        throw new Error(`block ${n + 1} does not follow block ${n}`);
      }
      pending.unshift(fetched);
      if (pending.length > sealCheckBound && pending.length % FAR_BATCH === 0) progress(readingStage(pending.length));
    }
    // Far behind: smaller batches, each preceded by how many are checked.
    const far = pending.length > sealCheckBound;
    let waits = 0;
    for (let i = 0; i < pending.length; ) {
      if (far) progress(headersStage(i, pending.length));
      const part = pending.slice(i, i + (far ? FAR_BATCH : CHAIN_BATCH));
      const added = await prover.request("chainAdd", {
        now: clock(),
        headers: part.map(({ header, rlp }) => ({ hash: header.hash, rlp })),
      });
      for (const { header, rlp, record } of part.slice(0, added.adopted)) {
        hc.known.set(record.hash, { ...header, rlpHex: toHex(rlp) });
        hc.records.set(record.hash, record);
      }
      // A scan can adopt a different branch even after receipt checking
      // finished. Retire the displaced successes before displaying it.
      if (added.removed > 0n) retireReplaced(hc, added.best.hash);
      i += added.adopted;
      const { refused } = added;
      if (!refused) continue;
      if (refused.why === "hash") throw notTheHash(Number(refused.number));
      // A header that passes every check but is dated more than the drift
      // ahead of this clock is offered again once the clock has caught up,
      // a few times; past that it is refused like any other.
      if (refused.why === "ahead" && waits < AHEAD_WAITS) {
        waits += 1;
        const ahead = Number(pending[i].header.timestamp) - hc.network.params.futureDrift - clock();
        progress(`waiting for this device's clock to reach block ${refused.number}'s time`);
        await sleep(Math.min(Math.max(ahead, 0) + 1, AHEAD_WAIT_S) * 1000);
        continue;
      }
      throw powFailed(`block ${refused.number}: ${refused.reason}`);
    }
    const view = await prover.request("chainView", { hash: fromHex(tipHash, 32), from: 1, to: 0 });
    if (view.confirmations === 0n) {
      throw new ChainRefused(
        `the endpoint's chain, with its tip at block ${top}, has less proof of work than the chain this page has already checked ` +
          `(tip at block ${view.best.height}): the app keeps the heavier chain and ${NO_CONFIRMATIONS}`,
      );
    }
    // An ancestor of the selected tip also has positive confirmations.
    // It cannot replace that tip for a balance scan or a drop decision.
    if (toHex(view.best.hash) !== tipHash) throw new Error("the endpoint is behind the checked chain; refresh later");
    if (hc.network.coinProofs) {
      // A cold verification can take several intervals. Catch up from
      // the just-verified branch instead of comparing a now old height
      // with the public heads or asking the user to retry manually.
      if (clock() - sampledAt >= hc.network.params.blockTime) {
        if (resamples >= 2) throw new ChainRefused("the checked tip is no longer current; refresh to catch up");
        hc.lastTip = top;
        hc.coverSaved = false;
        return syncTip(hc, resamples + 1);
      }
      const observedAt = clock();
      await agreeOnTip(hc, hc.known.get(tipHash));
      checkTipWork(hc.startHeader, hc.network, hc.known.get(tipHash), view.best.work, clock());
      hc.confirmedView = { top, tipHash, work: view.best.work, observedAt };
    }
    // A fresh worker can adopt a different branch without removing any
    // headers. Compare prior confirmations only once the full tip is checked.
    if (hc.reconcileDone) {
      retireReplaced(hc, view.best.hash);
      hc.reconcileDone = false;
    }
    state.chainRefused = null;
    hc.lastTip = top;
    hc.coverSaved = false;
    await saveAdopted(hc, view.best);
    return hc.known.get(tipHash);
  }

  async function blockNumber() {
    return (await syncTip()).number;
  }

  // The headers of the page's best chain at heights `from` to `to`, which
  // the last syncTip reached.
  async function chainRange(from, to, hc = headerChain) {
    if (!hc) throw new Error("the page holds no header chain yet");
    if (from < hc.startHeight) throw new Error(`block ${from} is below the start this build pins, block ${hc.startHeight}`);
    const { hashes } = await prover.request("chainView", { hash: new Uint8Array(32), from, to });
    return hashes.map((hash) => hc.known.get(toHex(hash)));
  }

  // Block `number`'s header on the page's best chain.
  async function headerAt(number) {
    return (await chainRange(number, number))[0];
  }

  // Every coin tree as of `tip` (a header syncTip adopted), from tree 0 to
  // the tip's (fetchTrees). A full earlier tree's final root must be the
  // coin root of a header of the page's best chain, possibly before the
  // pin. Only rollover needs the earlier headers at this step.
  // Each full earlier tree carries `finalHeight`, the first block of that
  // chain whose header carries its final root (null for the tip's tree).
  async function readTrees(tip, { keepNotes = true } = {}) {
    const finalAt = new Map();
    const headerWithRoot = async (root) => {
      const blocks = await chainRange(headerChain.startHeight, tip.number);
      const earlier = await ensurePrePinHeaders(headerChain, blocks[0]);
      const holds = (b) => b && equalBytes(b.coinTreeRoot, root);
      const block = earlier.find(holds) ?? blocks.find(holds);
      if (block) finalAt.set(toHex(root), block.number);
      return Boolean(block);
    };
    // Page roots bind leaves only. Reuse public receipt logs only on a
    // verified extension of their original branch. The usual receipt,
    // marker, prefix and tree checks still run before opening any note.
    const hc = headerChain;
    const previous = hc.checkedPages;
    let reuse;
    if (previous && previous.endpoint === rpc.url && previous.height <= tip.number &&
        equalBytes((await headerAt(previous.height)).hash, previous.hash)) {
      reuse = (index, page, root) => {
        const saved = previous.pages.get(`${index}:${page}`);
        if (saved?.root && equalBytes(saved.root, root)) return saved.logs.map((log) => coinRecord(log, topicsHere()));
      };
    } else {
      hc.checkedPages = null;
    }
    const trees = await readAllTrees(rpc, prover, tip, { headerWithRoot, treeDepth, treeLeaves, keepNotes }, reuse);
    for (const tree of trees) tree.finalHeight = tree === trees.at(-1) ? null : finalAt.get(toHex(tree.root));
    return trees;
  }

  // The hex first topics of a commit log and of a reveal log (both reveal
  // versions share it), K(tag) of their tags (client/src/hash.rs: Keccak-256 of the
  // tag's length byte and the tag), asked of the worker once per page
  // session.
  let logTopics = null;
  // The same topics hashed in the page when reading the checked logs.
  let logTopicsHere = null;
  const tagBytes = (tag) => concat([Uint8Array.of(tag.length), new TextEncoder().encode(tag)]);
  function topicsHere() {
    const here = (tag) => toHex(keccak256(tagBytes(tag)));
    logTopicsHere ??= {
      commit: here(COMMIT_RECEIPT_TAG),
      reveal: here(REVEAL_RECEIPT_TAG),
      policyReveal: here(POLICY_REVEAL_RECEIPT_TAG),
    };
    return logTopicsHere;
  }
  async function coinLogTopics() {
    const topic = async (tag) => toHex((await prover.request("keccak256", { bytes: tagBytes(tag) })).hash);
    logTopics ??= {
      commit: await topic(COMMIT_RECEIPT_TAG),
      reveal: await topic(REVEAL_RECEIPT_TAG),
      policyReveal: await topic(POLICY_REVEAL_RECEIPT_TAG),
    };
    return logTopics;
  }

  // The chain as of its tip: headers of the page's best chain, each the
  // parent of the next, from LEAF_WINDOW blocks below the settled block (or
  // from the start) up to the tip, which covers the settled block, the fee
  // window and the block the markers are read at.
  async function readChain() {
    const chainId = quantity(await rpc.call("eth_chainId"));
    const hc = await chainFor(chainId);
    const tip = await syncTip(hc);
    const top = tip.number;
    const settled = settledHeight(top);
    const low = Math.max(settled === null || settled < LEAF_WINDOW ? 0 : settled - LEAF_WINDOW, hc.startHeight);
    const headers = await chainRange(low, top, hc);
    const at = (n) => {
      if (n < low || n > top) throw new Error(`block ${n} is outside the headers read`);
      return headers[n - low];
    };
    const genesis = { hash: fromHex(hc.network.genesisHash, 32) };
    return { hc, chainId, settled, low, headers, at, tip, genesis };
  }

  // Fetches and hash-chain-verifies headers 0 .. hc.startHeight - 1 anchored to
  // startBlock.parentHash (and genesisHash) when running from a pinned start,
  // without running RandomX PoW on pre-pin headers. Cached on hc for the session.
  async function ensurePrePinHeaders(hc, startBlock) {
    if (hc.startHeight === 0) return [];
    const wantParent = toHex(startBlock.parentHash);
    if (hc.prePinHeaders && hc.prePinHeaders.length === hc.startHeight && toHex(hc.prePinHeaders.at(-1).hash) === wantParent) {
      return hc.prePinHeaders;
    }
    const prePin = [];
    for (let base = 0; base < hc.startHeight; base += HEADER_BATCH) {
      const batch = await rpc.historicalHeaders(base, Math.min(HEADER_BATCH, hc.startHeight - base));
      for (let i = 0; i < batch.length; i++) {
        const { header, rlp } = parseRequestedHeader(batch[i], base + i);
        const computed = toHex(keccak256(rlp));
        if (computed !== toHex(header.hash)) {
          throw receiptsRefused(`pre-pin block ${header.number} does not hash to the hash returned`);
        }
        prePin.push({ ...header, rlpHex: toHex(rlp) });
      }
    }
    const wantGenesis = String(hc.network.genesisHash).toLowerCase();
    if (toHex(prePin[0].hash) !== wantGenesis) {
      throw receiptsRefused("pre-pin block 0 does not match this network's genesis hash");
    }
    for (let i = 1; i < prePin.length; i += 1) {
      if (toHex(prePin[i].parentHash) !== toHex(prePin[i - 1].hash)) {
        throw receiptsRefused(`pre-pin block ${i} does not follow block ${i - 1}`);
      }
    }
    if (toHex(prePin.at(-1).hash) !== wantParent) {
      throw receiptsRefused(`pinned start block ${hc.startHeight} does not follow pre-pin block ${hc.startHeight - 1}`);
    }
    hc.prePinHeaders = prePin;
    return prePin;
  }

  // Search backwards from the exact checkpoint. The empty coin root is
  // only a hint. The worker hashes and links every RLP to its selected
  // start and checks all three roots at the boundary. Only a complete
  // public path is cached here. Each batch is bounded, but the number
  // of batches still depends on how long the chain has held coins.
  async function recoveryHeaders(hc, startBlock) {
    if (hc.recovery && equalBytes(hc.recovery.start, startBlock.hash)) return hc.recovery.headers;
    const start = { height: hc.startHeight, blockHash: startBlock.hash };
    const save = (headers) => {
      hc.recovery = { start: startBlock.hash, headers };
      return headers;
    };
    try {
      if ((await prover.request("pristineCoins", start)).pristine === true) return save(hc.stream ? null : []);
      const empty = zerosOf(TREE_DEPTH)[TREE_DEPTH];
      if (equalBytes(startBlock.coinTreeRoot, empty)) throw new Error("the checkpoint's empty coin roots disagree");
      const descending = [];
      let prefix = null;
      let child = startBlock;
      while (child.number > 0) {
        // Do not include genesis in a speculative batch. Read it only
        // when its immediate child is already known to contain coins.
        const count = Math.min(HEADER_BATCH, Math.max(1, child.number - 1), Math.max(8, hc.startHeight - child.number));
        const batch = await rpc.historicalHeaders(child.number - count, count);
        const path = { height: child.number, blockHash: child.hash, headers: [] };
        const part = [];
        while (batch.length) {
          const { header, rlp } = parseRequestedHeader(batch.pop(), child.number - 1);
          if (!equalBytes(header.hash, child.parentHash)) {
            throw new Error(`block ${header.number} is not the checked parent of block ${child.number}`);
          }
          if (header.number === 0 && toHex(header.hash) !== hc.network.genesisHash.toLowerCase()) {
            throw new Error("block 0 does not match this network's genesis hash");
          }
          path.headers.push(rlp);
          const { number, hash, coinTreeRoot } = header;
          part.push({ ...header, rlp });
          if (!hc.stream) descending.push({ number, hash, coinTreeRoot });
          child = header;
          if (equalBytes(coinTreeRoot, empty)) break;
        }
        const checked = await prover.request("coinAncestor", path);
        if (checked.height !== BigInt(child.number) || !equalBytes(checked.hash, child.hash)) {
          throw new Error("the checked ancestor differs from the requested one");
        }
        if (checked.pristine !== equalBytes(child.coinTreeRoot, empty)) {
          throw new Error("the earlier empty coin roots disagree");
        }
        // Check each authenticated batch before discarding its raw
        // headers. The worker checks the entire forward chain later,
        // before the wallet opens a note, including on a partial retry.
        await holdReceipts(hc, part.reverse(), { skipEmpty: true });
        // Keep only bounded groups of public frame references, linked
        // in forward order. Never flatten the production history.
        if (hc.stream) prefix = { ids: part.map((block) => toHex(block.hash)), next: prefix };
        if (checked.pristine) return save(hc.stream ? { first: child, prefix } : descending.reverse());
      }
      throw new Error("the initial coin tree is not empty");
    } catch (err) {
      if (isWorkerTimeout(err) || err instanceof ChainRefused) throw err;
      throw receiptsRefused(err.message);
    }
  }

  // Holds the receipts of `blocks` (headers of the page's chain `hc`, in
  // block order): those of each block the worker does not hold yet are asked
  // for by the block's hash, one after another in block order, checked by the
  // worker against the receiptsRoot of the header the chain holds for that
  // hash and kept for the page session in `hc.receipts`. A block
  // already held is not asked for again. Anything the endpoint does not
  // return, returns malformed or returns against the header is refused.
  async function holdReceipts(hc, blocks, { skipEmpty = false } = {}) {
    const limit = hc.stream ? STREAM_BATCH_BYTES : RECEIPT_BATCH_BYTES;
    const missing = blocks.filter((block) => !hc.receipts.has(toHex(block.hash)));
    for (let i = 0; i < missing.length; ) {
      const first = i;
      const fetched = [];
      const logs = [];
      let bytes = 0;
      while (i < missing.length && fetched.length < CHAIN_BATCH && bytes < limit) {
        const block = missing[i++];
        if (skipEmpty && block.receiptsRoot && toHex(block.receiptsRoot) === EMPTY_RECEIPTS_ROOT) {
          fetched.push({ header: block.rlp ?? fromHex(block.rlpHex), receipts: [] });
          if (!hc.stream) logs.push([]);
          continue;
        }
        let list;
        try {
          // Bulk recovery can include a full small tree in one fixture
          // block. Keep a separate transport bound for these large lists.
          list = await rpc.call("eth_getBlockReceipts", [toHex(block.hash)], 64 * 1024 * 1024);
        } catch (err) {
          throw receiptsRefused(`the endpoint did not return the receipts of block ${block.number}: ${err.message}`);
        }
        if (!Array.isArray(list)) throw receiptsRefused(`the endpoint did not return the receipts of block ${block.number}`);
        let receipts;
        try {
          receipts = list.map(receiptBytes);
        } catch (err) {
          throw receiptsRefused(`a receipt of block ${block.number} is malformed: ${err.message}`);
        }
        fetched.push({ header: block.rlp ?? fromHex(block.rlpHex), receipts });
        for (const receipt of receipts) bytes += receipt.length;
        if (!hc.stream) logs.push(coinLogsOf(list));
      }
      try {
        if (hc.stream) {
          const { frames } = await prover.request("coinFrames", { blocks: fetched });
          if (!Array.isArray(frames) || frames.length !== fetched.length) throw new Error("missing checked coin frames");
          for (const [j, frame] of frames.entries()) {
            const block = missing[first + j];
            checkFrame(frame, block);
            hc.receipts.set(toHex(block.hash), new Blob([frame]));
          }
          continue;
        }
        const checked = await prover.request("receiptsAdd", { blocks: fetched });
        if (hc.network.coinProofs && checked?.ok !== true) throw new Error("the worker did not check the block receipts");
      } catch (err) {
        if (isWorkerTimeout(err)) throw err;
        throw receiptsRefused(err.message);
      }
      logs.forEach((entries, j) => {
        const block = missing[first + j];
        const id = toHex(block.hash);
        hc.receipts.set(id, entries);
      });
    }
  }

  // Use the same public block order and byte limits for both worker
  // passes. Re-read immutable bytes, never a response from the endpoint.
  async function* frameBatches(hc, prefix, blocks) {
    function* ids() {
      for (let part = prefix; part; part = part.next) yield* part.ids;
      for (const block of blocks) yield toHex(block.hash);
    }
    let batch = [];
    let bytes = 0;
    for (const id of ids()) {
      const blob = hc.receipts.get(id);
      if (!blob) throw new Error("missing checked coin frame");
      batch.push(blob.arrayBuffer().then((buffer) => new Uint8Array(buffer)));
      bytes += blob.size;
      if (batch.length === CHAIN_BATCH || bytes >= STREAM_BATCH_BYTES) {
        yield await Promise.all(batch);
        batch = [];
        bytes = 0;
      }
    }
    if (batch.length) yield await Promise.all(batch);
  }

  // Check the empty boundary, all block roots and the selected end before
  // supplying a key. Keep one summary per tree and just the anchors the
  // reveal rule needs. Counts must represent a full 2^32 leaves exactly.
  // The worker separately checks the boundary, prior tip and tree
  // against its selected branch. A miss always starts at the original
  // empty boundary. The network work is complete before this choice.
  async function resumePrefix(chain, blocks, saved) {
    if (!saved || saved.hc !== chain.hc || chain.settled === null) return null;
    const { height, blockHash, oldTip, oldHash } = saved.anchor;
    const at = (n) => blocks[n - chain.hc.startHeight];
    if (height > chain.settled || !at(height) || !at(oldTip) ||
        !equalBytes(at(height).hash, blockHash) || !equalBytes(at(oldTip).hash, oldHash)) return null;
    const reply = await prover.request("resumeCoins", saved.anchor);
    if (reply?.resumed === false) return null;
    if (reply?.resumed !== true) throw new Error("missing checked coin boundary");
    return saved;
  }

  async function verifyStream(chain, prePin, blocks, markerAnchor, saved = null) {
    try {
      if (!equalBytes(markerAnchor.hash, chain.tip.hash)) throw new Error("the marker anchor is not the checked tip");
      const first = prePin?.first ?? blocks[0];
      const prior = await resumePrefix(chain, blocks, saved);
      const restart = () => verifyStream(chain, prePin, blocks, markerAnchor);
      const tail = prior ? blocks.slice(prior.anchor.height + 1 - chain.hc.startHeight) : blocks;
      const batches = () => frameBatches(chain.hc, prior ? null : prePin?.prefix, tail);
      const trees = [];
      const rootHeaders = [first];
      const rootCounts = [0];
      let tree;
      if (prior) {
        tree = { treeIndex: 0, count: prior.anchor.count, finalHeight: null };
        trees.push(tree);
        if (prior.anchor.height === chain.settled) {
          rootHeaders.push(chain.at(chain.settled));
          rootCounts.push(tree.count);
        }
      } else {
        const begin = await prover.request("beginCoins", { height: first.number, blockHash: first.hash });
        if (begin?.ok !== true) throw new Error("the worker did not check the empty coin tree");
      }
      for await (const frames of batches()) {
        const { places } = await prover.request("verifyCoins", { frames });
        if (!Array.isArray(places) || places.length !== frames.length) throw new Error("missing coin tree counts");
        for (const [i, frame] of frames.entries()) {
          const view = frameView(frame);
          const number = Number(view.getBigUint64(0));
          const added = view.getUint32(FRAME_HEADER - 4);
          if (!tree || (tree.count === LEAVES_PER_TREE && added)) {
            tree = { treeIndex: trees.length, count: 0, finalHeight: null };
            trees.push(tree);
          }
          tree.count += added;
          if (tree.count > LEAVES_PER_TREE || places[i].count !== tree.count || places[i].treeIndex !== tree.treeIndex) {
            throw new Error(`the checked coin tree count differs from block ${number}`);
          }
          if (tree.count === LEAVES_PER_TREE && tree.finalHeight === null) {
            tree.finalHeight = number;
            tree.root = frame.slice(72, 104);
          }
          if (number === chain.settled) {
            rootHeaders.push({ number, coinTreeRoot: frame.slice(72, 104) });
            rootCounts.push(tree.count);
          }
        }
      }
      if ((await prover.request("sealCoins", {}))?.ok !== true) throw new Error("the worker did not check the coin history");
      const settledAt = chain.settled === null ? null : 1;
      if (settledAt !== null && !rootHeaders[settledAt]) throw new Error("the checked window does not reach the settled block");
      // On rollover the older final roots require the full tree list.
      if (prior && trees.length !== 1) return await restart();
      return { batches, trees, rootHeaders, rootCounts, settledAt, prior, restart };
    } catch (err) {
      if (isWorkerTimeout(err)) throw err;
      throw receiptsRefused(err.message);
    }
  }

  // The worker checks each batch against the sealed history. Only the
  // wallet's own results and the current coin's path survive a batch.
  async function openStream(chain, fee, key, checked) {
    const { batches, trees, rootHeaders, rootCounts, settledAt, prior, restart } = checked;
    // A changed selection can require an earlier coin's path and the
    // count for another amount. Replay the same immutable bytes locally.
    // No extra public request may depend on what the key opened.
    const replay = async () => openStream(chain, fee, key, await restart());
    if (prior && !prior.local) return replay();
    const old = prior?.local;
    const found = old ? old.found.slice() : [];
    const stream = { birth: old?.birth ?? null, path: old && prior.anchor.height === chain.settled ? old.path : null };
    let current = old?.current ?? null;
    const eligible = settledAt !== null && chain.settled >= chain.hc.startHeight &&
      trees.length === 1 && trees[0].count < LEAVES_PER_TREE;
    let complete = eligible;
    let starting = !!old;
    let changed = false;
    let finished = false;
    try {
      for await (const frames of batches()) {
        const args = { frames, chainId: chain.chainId, key };
        if (starting) {
          args.prior = current ? { position: current.position, commitment: current.commitment, path: old.path } : null;
          starting = false;
        }
        const opened = await prover.request("openCoins", args);
        if (old && opened.found.length) changed = true;
        for (const { coin, height, root } of checkedBirths(frames, opened.found)) {
          const previous = found.at(-1);
          if (previous && (previous.treeIndex > coin.treeIndex ||
              (previous.treeIndex === coin.treeIndex && previous.position >= coin.position))) {
            throw new Error("a recovered coin is repeated or out of order");
          }
          if (height > chain.settled) complete = false;
          found.push(coin);
          if (!coin.spent) {
            current = coin;
            stream.birth = { height, root };
            stream.path = null;
          }
        }
        for (const { treeIndex, position, path } of opened.paths) {
          if (!current || treeIndex !== current.treeIndex || position !== current.position) continue;
          if (stream.path || !(path instanceof Uint8Array) || path.length !== TREE_DEPTH * 32) {
            throw new Error("the recovered coin path is invalid");
          }
          stream.path = path;
        }
      }
      if ((await prover.request("finishCoins", {}))?.ok !== true) throw new Error("incomplete coin recovery");
      finished = true;
      if (changed) return replay();
      if (current && !stream.path && (current.treeIndex < trees.length - 1 ||
          (chain.settled !== null && stream.birth.height <= chain.settled))) {
        throw new Error("the recovered coin path is missing");
      }
      // Count exact public amounts locally, even for a missing key. Never
      // build an index of every amount or ask the network about this one.
      const amount = word(current?.amount ?? 0n);
      const live = new Set(old ? old.found.filter((coin) => !coin.spent).map((coin) => toHex(coin.marker)) : []);
      // Carry only the amount count through the old boundary. The two
      // following blocks must be replayed and counted exactly once.
      let matches = old?.matches ?? 0;
      let settledMatches = matches;
      for await (const frames of batches()) {
        for (const frame of frames) {
          for (let at = FRAME_HEADER; at < frame.length; at += FRAME_RECORD) {
            const field = frame.subarray(at + FRAME_AMOUNT, at + FRAME_RECORD);
            if (frame[at + FRAME_SALT] === 1) {
              if (equalBytes(field, amount)) matches += 1;
            } else if (live.size && live.has(toHex(field))) {
              changed = true;
            }
          }
          if (Number(frameView(frame).getBigUint64(0)) === chain.settled) settledMatches = matches;
        }
      }
      if (changed) return replay();
      const commitsByAmount = new Map(current ? [[current.amount, matches]] : []);
      const result = { chain, fee, found, stream, trees, rootHeaders, rootCounts, settledAt, commitsByAmount };
      if (eligible && state.summon?.key === key && chain.hc === headerChain) {
        previousScan = {
          key, hc: chain.hc,
          anchor: {
            chainId: chain.chainId, oldTip: chain.tip.number, oldHash: chain.tip.hash,
            height: chain.settled, blockHash: chain.at(chain.settled).hash, treeIndex: 0, count: rootCounts[settledAt],
          },
          // A recent match can change the path on settlement. Preserve
          // the same public checks but repeat the private scan in full.
          local: complete ? { found, current, ...stream, matches: settledMatches } : null,
        };
      }
      return result;
    } catch (err) {
      if (isWorkerTimeout(err)) throw err;
      throw new ChainRefused(`coin recovery failed (${err.message}), refresh to check again`);
    } finally {
      if (!finished) await prover.request("discardCoins", {});
    }
  }

  // From a proved empty boundary, every record comes from the checked
  // receipts. Split only after a block fills a tree. Derive all positions
  // from append order and never allocate from a claimed index or count.
  function receiptTrees(blockRecords, blocks) {
    const trees = [];
    let records = [];
    let last;
    function finish(final) {
      const treeIndex = trees.length;
      const root = final ? last.coinTreeRoot : blocks.at(-1).coinTreeRoot;
      if (trees.some((tree) => equalBytes(tree.root, root))) throw new Error("a coin tree root was repeated");
      trees.push({ treeIndex, count: records.length, root, ...packRecords(records, treeIndex, 0, true),
        finalHeight: final ? last.number : null });
    }
    for (let i = 0; i < blocks.length; i += 1) {
      const added = blockRecords[i];
      if (!added.length) continue;
      if (records.length === treeLeaves) {
        finish(true);
        records = [];
      }
      if (records.length + added.length > treeLeaves) throw new Error("a block appended across coin trees");
      for (const record of added) records.push(record);
      last = blocks[i];
    }
    finish(false);
    return trees;
  }

  // Hold and check receipts from a verified empty starting state. Every
  // block from there through the selected tip must link in order.
  async function checkReceipts(chain, trees, markerAnchor, saved) {
    const { hc, tip } = chain;
    progress("checking the coin tree against the block receipts");
    const blocks = await chainRange(hc.startHeight, tip.number, hc);
    if (blocks.length === 0 || blocks.some((block) => !block)) {
      throw receiptsRefused("the page's chain does not hold every block from its start to the tip");
    }
    for (let i = 1; i < blocks.length; i += 1) {
      if (toHex(blocks[i].parentHash) !== toHex(blocks[i - 1].hash)) {
        throw receiptsRefused(`block ${hc.startHeight + i} of the page's chain does not follow the one before`);
      }
    }
    if (toHex(blocks.at(-1).hash) !== toHex(tip.hash)) throw receiptsRefused("the page's chain does not end at the tip read");
    const reconstruct = trees === null;
    const prePin = reconstruct ? await recoveryHeaders(hc, blocks[0]) : await ensurePrePinHeaders(hc, blocks[0]);
    if (!reconstruct && prePin.length > 0) await holdReceipts(hc, prePin, { skipEmpty: true });
    await holdReceipts(hc, blocks, { skipEmpty: reconstruct });
    if (hc.stream) return verifyStream(chain, prePin, blocks, markerAnchor, saved);
    const allBlocks = prePin.length > 0 ? [...prePin, ...blocks] : blocks;
    const startHeight = allBlocks[0].number;
    const markerBlocks = markerAnchor.number - startHeight + 1;
    if (markerBlocks < 1 || markerBlocks > allBlocks.length) {
      throw receiptsRefused(`the markers were read at block ${markerAnchor.number}, outside the verified chain`);
    }
    const appends = new Uint32Array(allBlocks.length);
    const commitsByAmount = new Map();
    const markers = [];
    // The worker checks tree 0. Keep the records to reconstruct the trees
    // or for the same comparison over all trees on a rolled-over chain.
    // Hold at most 256 pages of references to public logs already in
    // hc.receipts. No second copy of the notes, keys or restore results.
    const pages = new Map();
    const rolled = trees?.length > 1;
    const blockRecords = reconstruct || rolled ? [] : null;
    const topics = rolled ? await coinLogTopics() : topicsHere();
    try {
      for (let i = 0; i < allBlocks.length; i += 1) {
        const logs = hc.receipts.get(toHex(allBlocks[i].hash));
        appends[i] = logs.length;
        const records = blockRecords ? [] : null;
        for (const log of logs) {
          const record = coinRecord(log, topics);
          if (record.marker && i < markerBlocks) markers.push(record.marker);
          if (record.v !== null) commitsByAmount.set(record.v, (commitsByAmount.get(record.v) ?? 0) + 1);
          records?.push(record);
          if (!reconstruct) {
            const page = Math.floor(record.position / PAGE_LEAVES);
            const name = `${record.treeIndex}:${page}`;
            if (!pages.has(name) && pages.size < MAX_SAVED_PAGES) {
              const root = trees[record.treeIndex]?.pageRoots.slice(page * 32, (page + 1) * 32);
              pages.set(name, { root, logs: [] });
            }
            const saved = pages.get(name);
            if (saved && saved.logs.length < PAGE_LEAVES) saved.logs.push(log);
          }
        }
        blockRecords?.push(records);
      }
      const spent = concat(markers);
      const hashes = allBlocks.map((block) => block.hash);
      if (reconstruct) {
        if ((await prover.request("checkCoinSpends", { hashes })).ok !== true) {
          throw new Error("the worker did not check the spent markers");
        }
        trees = receiptTrees(blockRecords, allBlocks);
      }
      if (trees.length > 1) {
        checkTreesAgainstReceipts({
          trees,
          blockRecords,
          start: { treeIndex: 0, count: 0 },
          treeLeaves,
          markerBlocks,
          fromGenesis: true,
          markers: spent,
        });
        if (reconstruct) {
          // A block cannot cross the rollover. Compare each tree with
          // its exact span of independently decoded worker receipts,
          // including every note, salt and marker in that span.
          let first = 0;
          for (const tree of trees) {
            const end = tree.finalHeight === null ? hashes.length : tree.finalHeight - startHeight + 1;
            const span = blockRecords.slice(first, end);
            const checked = await prover.request("receiptsCheck", {
              hashes: hashes.slice(first, end),
              treeIndex: tree.treeIndex,
              fromGenesis: true,
              start: 0,
              records: tree.records,
              salts: tree.salts,
              markerBlocks: span.length,
              markers: heldMarkers(span, span.length),
            });
            if (checked?.ok !== true) throw new Error("the worker did not check the coin tree");
            first = end;
          }
        }
      } else {
        const checked = await prover.request("receiptsCheck", {
          hashes,
          fromGenesis: true,
          start: 0,
          records: trees[0].records,
          salts: trees[0].salts,
          markerBlocks,
          markers: spent,
        });
        if (reconstruct && checked?.ok !== true) throw new Error("the worker did not check the coin tree");
      }
      const places = await checkCoinBlockRoots(prover, trees, allBlocks, appends, { treeDepth, treeLeaves, startHeight });
      if (!reconstruct && hc.endpoint === rpc.url) {
        hc.checkedPages = { endpoint: rpc.url, height: tip.number, hash: tip.hash, pages };
      }
      return { commitsByAmount, spent, blocks: allBlocks, places, trees };
    } catch (err) {
      if (isWorkerTimeout(err)) throw err;
      throw receiptsRefused(err.message);
    }
  }

  // Checks the key's highest-numbered coin restore found (every earlier
  // number is spent by construction) against the receipts of its own block
  // (spec 05, section 8, item 5): every block of
  // the page's chain from its start to the tip (`blocks`, checkReceipts) is
  // placed at its verified leaf count. The coin's block is the first
  // whose place is past the coin's position (blockOfPosition). On the
  // public network the check is entirely local. On other networks its
  // receipts are asked for with those of decoys, RECEIPT_BLOCKS blocks of the
  // chain in all, the same ones on every scan of the coin (blockSets), by
  // holdReceipts. The one coin tree record of those receipts at the coin's
  // tree index and position must hold the tree's leaf, note and salt there.
  // A key with no coin asks for its own fixed blocks with no real one among
  // them. Blocks already held are never asked for again.
  async function checkHighestCoin(chain, trees, places, blocks, found) {
    const { hc, tip } = chain;
    const coin = found.reduce((best, c) => (best === null || BigInt(c.number) > BigInt(best.number) ? c : best), null);
    let id = `${chain.chainId}:none`;
    let real = null;
    if (coin) {
      const treeIndex = coin.treeIndex ?? 0;
      id = `${chain.chainId}:${treeIndex}:${coin.position}`;
      const at = blockOfPosition(places, treeIndex, coin.position);
      if (at === null) throw receiptsRefused(`no block of the page's chain holds position ${coin.position} of coin tree ${treeIndex}`);
      real = { treeIndex, position: coin.position, block: blocks[at] };
    }
    if (!hc.network.coinProofs) {
      const firstHeight = blocks[0].number;
      const numbers = blockSets.blocksFor(id, { first: firstHeight, last: tip.number, real: real && real.block.number });
      await holdReceipts(hc, numbers.map((n) => blocks[n - firstHeight]));
    }
    if (real === null) return;
    const { treeIndex, position, block } = real;
    try {
      const tree = trees.find((t) => t.treeIndex === treeIndex);
      if (!tree || position >= tree.count) throw new Error(`the leaf at position ${position} of coin tree ${treeIndex} is missing`);
      const at = position * (32 + NOTE_BYTES);
      const records = hc.receipts.get(toHex(block.hash)).map((log) => coinRecord(log, topicsHere()));
      checkRecord(findRecord(records, treeIndex, position), {
        leaf: tree.records.slice(at, at + 32),
        note: tree.records.slice(at + 32, at + 32 + NOTE_BYTES),
        salt: tree.salts[position] ?? null,
      });
    } catch (err) {
      throw receiptsRefused(err.message);
    }
  }

  // Everything the endpoint is asked for a key is asked before the key is
  // tried on a note. The public headers and receipts, and any pages on
  // networks that require them, are fixed by the tip and by what the page
  // already holds, never by the key. The leaves are checked against the
  // coin roots. Since those roots do not cover notes or salts, the leaves,
  // notes and salts are also checked against the block receipts
  // (checkReceipts). An endpoint that altered, dropped, reordered, hid or
  // invented any of them is refused there, before restore, so nothing it sees
  // depends on the key; on every path after restore, found or not, the
  // requests are the same too.
  //
  // The spent markers are taken from those checked receipts, never from the
  // endpoint: those of the reveals of the blocks up to the marker anchor
  // (CONFIRMATIONS blocks below the tip, the tip's own included), so a key
  // shows claimed as soon as a block holds its coin's spend.
  //
  // Each header's place in the trees follows from the receipts, before
  // restore is asked about any key. A coin of an earlier tree uses that
  // tree's checked final root. For the tip's tree, rootCounts gives the
  // number of its leaves in every header, zero before that tree started.
  async function scanKey(key, resamples = 0, expectedChain = null) {
    const saved = previousScan?.key === key && state.summon?.key === key ? previousScan : null;
    previousScan = null;
    const chain = await readChain();
    if (expectedChain && chain.hc !== expectedChain) {
      throw new ChainRefused("the selected network changed during recovery; refresh before sending");
    }
    progress("reading the coin tree");
    const { hc } = chain;
    const pages = hc.network.coinProofs ? null : await readTrees(chain.tip);
    const markerAnchor = chain.at(Math.max(0, chain.tip.number - (CONFIRMATIONS - 1)));
    const fee = (await feeForNextBlock(chain.tip, async (n) => chain.at(n))).fee;
    const held = hc.receipts.size;
    const checked = await checkReceipts(chain, pages, markerAnchor, saved);
    // A cold history read can span several blocks. Recheck the selected
    // public branch and both witnesses before trying the key. Only an
    // exact tip match permits using this history for the balance.
    const elapsed = hc.network.coinProofs ? clock() - hc.confirmedView.observedAt : 0;
    if (hc.network.coinProofs && (hc.stream || held !== hc.receipts.size || elapsed < 0 || elapsed >= MAX_OBSERVATION) &&
        !equalBytes((await syncTip(hc)).hash, chain.tip.hash)) {
      if (resamples >= 2) throw new ChainRefused("the coin history changed during recovery; refresh to catch up");
      return scanKey(key, resamples + 1, hc);
    }
    if (hc.stream) {
      progress("looking for the key's coins");
      return openStream(chain, fee, key, checked);
    }
    const { commitsByAmount, spent, blocks, places, trees } = checked;
    const tree = trees.at(-1);
    const rootCounts = places.map((place) => (place.treeIndex === tree.treeIndex ? place.count : 0));
    const settledAt = chain.settled === null ? null : chain.settled - blocks[0].number;
    if (settledAt !== null && !places[settledAt]) throw receiptsRefused("the checked window does not reach the settled block");
    const settledPlace = settledAt === null ? null : places[settledAt];
    const settledLeaves = settledPlace === null ? tree.leaves : trees[settledPlace.treeIndex].leaves.slice(0, settledPlace.count * 32);
    progress("looking for the key's coins");
    // Use only authenticated append records. The network request pattern
    // above does not depend on the key or any decrypted note.
    const found = [];
    for (const t of trees) {
      const restored = await prover.request("restore", {
        chainId: chain.chainId,
        key,
        records: t.records,
        salts: t.salts,
        markers: spent,
        treeIndex: t.treeIndex,
      });
      found.push(...restored.found);
    }
    await checkHighestCoin(chain, trees, places, blocks, found);
    return { chain, trees, tree, rootHeaders: blocks, rootCounts, settledAt, settledLeaves, fee, found, commitsByAmount };
  }

  // The receipt of `hash`, or null while no block holds it.
  async function receiptOf(hash) {
    const receipt = await rpc.call("eth_getTransactionReceipt", [hash]);
    if (!receipt) return null;
    if (receipt.transactionHash != null && String(receipt.transactionHash).toLowerCase() !== String(hash).toLowerCase()) {
      throw new Error("the endpoint returned the receipt of another transaction");
    }
    if (quantity(receipt.status) !== 1n) throw new Error("the transaction failed in its block");
    return {
      blockNumber: Number(quantity(receipt.blockNumber)),
      blockHash: receipt.blockHash == null ? null : fromHex(receipt.blockHash, 32),
    };
  }

  async function waitReceipt(hash) {
    for (let i = 0; i < maxPolls; i += 1) {
      const receipt = await receiptOf(hash);
      if (receipt) return receipt;
      if (i + 1 < maxPolls) await sleep(pollMs);
    }
    throw new Error("no block holds the transaction yet; refresh later");
  }

  // The receipt of a reveal the node took when its tip was block
  // `sentAfter`, or null once the node no longer holds it and no block
  // does: its pool dropped it, so nothing was spent and it can be sent
  // again. A reveal the node still holds is waited for, as any transaction.
  async function waitTaken(hash, sentAfter) {
    for (let i = 0; i < maxPolls; i += 1) {
      const receipt = await receiptOf(hash);
      if (receipt) return receipt;
      if ((await blockNumber()) >= sentAfter + HELD_BLOCKS && !(await rpc.call("eth_getTransactionByHash", [hash]))) {
        // A block may have taken it between the two questions.
        return receiptOf(hash);
      }
      if (i + 1 < maxPolls) await sleep(pollMs);
    }
    throw new Error("no block holds the transaction yet; refresh later");
  }

  // The page's tip once it reaches block `needed`, from `top`, the tip last
  // read: one poll every `pollMs`, `maxPolls` at most, showing `stage`
  // meanwhile.
  async function untilBlock(needed, top, stage = `waiting for block ${needed}`) {
    for (let i = 0; top < needed; i += 1) {
      if (i >= maxPolls) throw new Error(`the chain has not reached block ${needed} yet; refresh later`);
      progress(stage);
      await sleep(pollMs);
      top = await blockNumber();
    }
    return top;
  }

  // Before a Summon is scanned and proved: the tip once, then a poll every
  // `pollMs` until the newest block holding a transaction this page sent
  // and shows Done (a Vanish commit, a reveal or a claim, in `ownSent`) is
  // SETTLE_DEPTH deep, then the Summon goes on with no step from the holder.
  // The page sent each of those transactions through the endpoint, so the
  // endpoint already knows their blocks, and the wait is the same whichever
  // key is summoned and whatever block holds its coin: it does not tell
  // the endpoint whether the key's coin is new or where it is. A coin this
  // page committed or left as a remainder is then settled; one from another
  // device whose block is not yet 2 deep fails as any reveal that cannot be
  // made does. `stage` is shown meanwhile, only on the page.
  async function settleFirst(stage) {
    const top = await blockNumber();
    const own = ownSent.filter((r) => r.stage === "done").map((r) => r.block);
    return untilBlock(own.length === 0 ? top : Math.max(...own) + SETTLE_DEPTH, top, stage);
  }

  // Look up only public block hashes and transaction slots. Authenticate
  // the receipt list before using its size to fetch additional transactions.
  async function evidenceReceipts(block) {
    const list = await rpc.call("eth_getBlockReceipts", [toHex(block.hash)], EVIDENCE_BYTES);
    if (!Array.isArray(list) || list.length < 1 || list.length > MAX_TRANSACTIONS) {
      throw new Error("the endpoint did not return the block's receipts");
    }
    return list;
  }

  async function confirmAction(action, parent, block, trees, raw = null, supplied = null) {
    const { commitment, hash } = action;
    const added = trees && await coinInterval(prover, trees, parent.coinTreeRoot, block.coinTreeRoot, treeDepth);
    if (trees && !added) throw new Error(`the endpoint's tree does not match the header of block ${block.number}`);
    if (added && findLeaf(added.tree.leaves, commitment, added.before, added.after) < 0) {
      throw new Error(`block ${block.number} does not hold the transaction's new coin; it has not settled`);
    }
    // Both requests name fixed public blocks. Neither depends on the
    // other's answer. Do not request other transactions until the
    // receipt list is authenticated.
    const [parentState, list] = await Promise.all([
      trees ? undefined : coinProof(rpc, parent),
      supplied ?? evidenceReceipts(block),
    ]);
    const receipts = list.map(receiptBytes);
    // A one-transaction block normally needs no further download. Reuse
    // the bytes just sent while this call still has them. A receipt's
    // transactionHash can suggest a slot but cannot prove it.
    const local = !raw ? -1 : list.length === 1 ? 0 :
      list.findIndex((r) => r.transactionHash?.toLowerCase() === hash);
    if (list.length > 1 || local < 0) {
      const { root } = await prover.request("receiptsRoot", { receipts });
      if (!equalBytes(root, block.receiptsRoot)) throw new Error("the receipts do not match the checked block");
    }
    const transactions = await blockTransactions(rpc, toHex(block.hash), list.length, local, raw, EVIDENCE_BYTES);
    const { treeIndex, position, stateChecked } = await prover.request("confirmCoin", {
      parentState,
      chainId: action.chainId,
      genesis: fromHex(headerChain.network.genesisHash, 32),
      txHash: fromHex(hash, 32),
      commitment,
      height: block.number,
      blockHash: block.hash,
      transactions,
      receipts,
    });
    if (!added && stateChecked !== true) throw new Error("the worker did not check the coin tree update");
    if (added && (treeIndex !== added.tree.treeIndex || !Number.isInteger(position) ||
        position < added.before || position >= added.after ||
        !equalBytes(added.tree.leaves.subarray(position * 32, (position + 1) * 32), commitment))) {
      throw new Error("the checked receipt does not identify the transaction's coin in the checked tree");
    }
    if (headerChain.network.coinProofs) {
      // Receipt and state evidence may themselves have taken time.
      const { tipHash, work } = headerChain.confirmedView;
      await agreeOnTip(headerChain, headerChain.known.get(tipHash));
      checkTipWork(headerChain.startHeader, headerChain.network, headerChain.known.get(tipHash), work, clock());
    }
    return { blockNumber: block.number, blockHash: block.hash, position };
  }

  // A receipt is a hint only. Require the approved transaction and its
  // successful effect at one index under both roots of the selected block.
  // The event must identify the very leaf appended by this block. The
  // first block counts for display. Spending keeps its separate depth rule.
  async function waitSettled(action, raw, sentAfter, receipt = null, reread = 0) {
    const { hash, commitment } = action;
    receipt ??= await waitReceipt(hash);
    progress("checking the block", true);
    let top = await blockNumber();
    if (headerChain.chainId !== action.chainId) throw new Error("the transaction belongs to another network");
    if (receipt.blockNumber <= sentAfter) {
      throw new Error(`the receipt names block ${receipt.blockNumber}, which was in the chain before the transaction was sent`);
    }
    if (receipt.blockNumber > top) {
      // A node can serve the receipt of a new block before it serves the
      // updated tip. Give that one-block gap one poll, within the existing
      // reread budget. Recheck both replies and the actual leaf as usual.
      if (reread === 0 && receipt.blockNumber === top + 1) {
        await sleep(pollMs);
        const again = await receiptOf(hash);
        if (again) return waitSettled(action, raw, sentAfter, again, reread + 1);
      }
      throw new Error(`the receipt names block ${receipt.blockNumber}, not a block of the chain`);
    }
    const needed = receipt.blockNumber + CONFIRMATIONS - 1;
    top = await untilBlock(needed, top);
    if (headerChain.chainId !== action.chainId) throw new Error("the transaction belongs to another network");
    const headers = await chainRange(receipt.blockNumber - 1, top);
    const [parent, block] = headers;
    const tip = headers[headers.length - 1];
    if (receipt.blockHash && toHex(receipt.blockHash) !== toHex(block.hash)) {
      if (!headerChain.network.coinProofs) {
        const trees = await readTrees(tip, { keepNotes: false });
        if (!trees.some((t) => findLeaf(t.leaves, commitment, 0, t.count) >= 0)) throw new DroppedError(block.number);
      }
      const again = reread < REREADS ? await receiptOf(hash) : null;
      if (!again) {
        if (headerChain.network.coinProofs) throw new Error("the transaction moved to another branch; check again later");
        throw new Error(`the transaction's new coin is in the chain, but the endpoint names no block of the chain for it; refresh later`);
      }
      return waitSettled(action, raw, sentAfter, again, reread + 1);
    }
    const trees = headerChain.network.coinProofs ? null : await readTrees(tip, { keepNotes: false });
    return confirmAction(action, parent, block, trees, raw);
  }

  function pendingAgain(record) {
    record.stage = "sent";
    const s = state.summon;
    if (s && (s.lastReveal === record || s.claim === record)) s.pinned ??= record.coin;
  }

  // A failed public reading may arrive while checking another operation.
  // Withdraw all visible inclusions on that network, keeping the transaction
  // identities and spent inputs available for a read-only check.
  function withdrawPublicInclusions() {
    if (!headerChain?.network.coinProofs) return;
    for (const record of [state.vanish, state.summon?.lastReveal, state.summon?.claim]) {
      if (record?.stage === "done" && record.chainId === headerChain.chainId) pendingAgain(record);
    }
  }

  function retireReplaced(hc, bestHash) {
    const confirmed = ownSent.filter((r) => r.stage === "done" && r.chainId === hc.chainId);
    let cursor = hc.known.get(toHex(bestHash));
    for (const record of confirmed.sort((a, b) => b.block - a.block)) {
      while (cursor && cursor.number > record.block) cursor = hc.known.get(toHex(cursor.parentHash));
      if (cursor && cursor.number === record.block && equalBytes(cursor.hash, record.blockHash)) continue;
      pendingAgain(record);
    }
  }

  // A moved payment may be in a later block while its individual
  // transaction lookup is still missing. Look for a hint by public block
  // hash only. Never treat a hint or a matching leaf as confirmation.
  async function recentHint(hash, top) {
    const from = Math.max(headerChain.startHeight + 1, top - 15);
    if (from > top) return null;
    const blocks = await chainRange(from, top);
    for (const block of blocks.reverse()) {
      if (toHex(block.receiptsRoot) === EMPTY_RECEIPTS_ROOT) continue;
      const list = await evidenceReceipts(block);
      if (list.some((r) => r?.transactionHash?.toLowerCase() === hash)) return { block, list };
    }
    return null;
  }

  // A previous success stands while the selected branch still holds that
  // exact block. Replacing it retires the old success before reading the
  // replacement. If a matching coin exists, require fresh evidence of the
  // precise payment or reveal. Missing evidence leaves it pending.
  async function recheckDone(record, what) {
    if (!record || !["sent", "done", "dropped"].includes(record.stage) || !record.commitment) return null;
    const was = record.stage;
    let tip;
    try {
      tip = await syncTip();
    } catch (err) {
      // Do not keep displaying a previous inclusion as current when the
      // public confirmation check has lost agreement. Keep the original
      // payment identity for a retry, never send it again here.
      if (was === "done" && headerChain?.network.coinProofs) {
        record.stage = "sent";
        const s = state.summon;
        if (s && (s.lastReveal === record || s.claim === record)) s.pinned ??= record.coin;
      }
      throw err;
    }
    const top = tip.number;
    if (headerChain.chainId !== record.chainId) {
      if (was === "done") record.stage = "sent";
      throw new Error("the transaction belongs to another network");
    }
    if (was === "done" && record.block <= top && toHex((await headerAt(record.block)).hash) === toHex(record.blockHash)) {
      return was;
    }
    if (was === "done") record.stage = "sent";
    // With bounded proofs an absent hint does not prove a payment
    // dropped. Keep it pending until inclusion on this branch is checked.
    const trees = headerChain.network.coinProofs ? null : await readTrees(tip, { keepNotes: false });
    if (trees && !trees.some((tree) => findLeaf(tree.leaves, record.commitment, 0, tree.count) >= 0)) {
      if (record.block != null) {
        record.stage = "dropped";
        record.dropped = droppedMessage(what, record.block);
      }
      return was;
    }
    record.stage = "sent";
    record.dropped = null;
    const hash = record.txHash;
    const receipt = await receiptOf(hash).catch(() => null);
    let hint = null;
    if (receipt && receipt.blockNumber > headerChain.startHeight && receipt.blockNumber <= top) {
      const block = await headerAt(receipt.blockNumber);
      if (!receipt.blockHash || equalBytes(receipt.blockHash, block.hash)) hint = { block };
    }
    hint ??= await recentHint(hash, top);
    if (!hint || hint.block.number + CONFIRMATIONS - 1 > top) return was;
    const parent = await headerAt(hint.block.number - 1);
    const action = { hash, commitment: record.commitment, chainId: record.chainId };
    const confirmed = await confirmAction(action, parent, hint.block, trees, null, hint.list);
    record.stage = "done";
    record.block = confirmed.blockNumber;
    record.blockHash = confirmed.blockHash;
    if (!ownSent.includes(record)) ownSent.push(record);
    return was;
  }

  // The worker's input for a reveal of the key's current coin; throws when
  // there is nothing to prove. With `pinned`, the coin a proof of this
  // reveal was already made for, only that coin may be proved: once it is
  // spent or no longer the key's current coin, the reveal sent before may
  // have gone through, and its remainder must not pay the same reveal again.
  async function revealArgs(scan, { key, kind, out, recipient, newKey, maxFee = null }, pinned = null) {
    const { current } = keyStatus(scan.found);
    if (!current) throw new Error("this key holds no unspent coin");
    if (pinned && !sameCoin(current, pinned)) {
      throw new Error("the coin this reveal spends is no longer unspent: the reveal sent before may have gone through; refresh");
    }
    const plan = await planReveal(prover, scan, current, progress);
    if (maxFee !== null && plan.fee > maxFee) {
      throw new Error(
        `the reveal fee of ${formatGhost(plan.fee)} SPECTER is more than the ${formatGhost(maxFee)} SPECTER the app allows`,
      );
    }
    const paid = (kind === "claim" ? 0n : out) + plan.fee;
    if (paid > current.amount) {
      throw new Error(
        `the coin holds ${formatGhost(current.amount)} SPECTER; with the fee of ${formatGhost(plan.fee)} SPECTER at most ${formatGhost(current.amount > plan.fee ? current.amount - plan.fee : 0n)} can go out`,
      );
    }
    if (treeDepth !== TREE_DEPTH && (await prover.request("testDepthProver")).depth !== treeDepth) {
      throw new Error(SMALL_TREE_REVEAL);
    }
    return {
      chainId: scan.chain.chainId,
      domain: plan.domain,
      kind,
      root: plan.root,
      recipient: fromHex(kind === "claim" ? ZERO_ADDRESS : recipient, 20),
      out: kind === "claim" ? 0n : out,
      fee: plan.fee,
      number: current.number,
      amount: current.amount,
      position: current.position,
      // The coin's salt as restore found it: the prover opens the coin with
      // it and salts the remainder too; it refuses a coin without one.
      salt: current.salt ?? null,
      ...(plan.path ? { path: plan.path } : { leaves: plan.leaves }),
      key,
      newKey,
    };
  }

  // Proves a reveal of the key's current coin and sends it. A proof whose
  // fee lapsed while it was being made is made again; a fee of the previous
  // window still counts while the next block's base fee is within its cover
  // limit (spec 07, section 5). Before each proof, when fewer than two blocks
  // of the next block's window are left or that block's base fee is already
  // above the window fee's cover limit, it waits a block at a time for the
  // next window's fee.
  //
  // After restore, every path, the one where the key holds no coin
  // included, asks the endpoint the same thing in the same order before
  // anything depends on the outcome: eth_blockNumber, the tip's header and
  // the fee for the next block. Only then does a failure surface, or the
  // reveal go out; sending the reveal is what links the connection to the
  // coin. A reveal that cannot be made is not proved at all: no stand-in
  // proof is made in its place, since a full proof only to say "no coin"
  // costs hundreds of megabytes and hides almost nothing. (A coin's proof
  // the worker itself refuses still takes a proof's time in the worker,
  // lib.rs, ghost_prove.)
  //
  // A Summon comes here only after settleFirst, so a coin this page
  // committed or left as a remainder is already SETTLE_DEPTH deep. A coin
  // that is not (planReveal's WaitError: one from another device, or after a
  // reorganisation) fails as above, its wait never shown to the endpoint.
  //
  // A send the node refuses because its head kept moving while it checked
  // the reveal (HEAD_MOVED) is the only one followed by more requests: after
  // a fixed `resendMs`, the tip once, its header and the fee for the next
  // block, then the same envelope while that fee is still the proof's and
  // its root has not gone stale (STALE_ROOT_DEPTH), or a new proof
  // otherwise. The tip need not hold still. After a proof's
  // HEAD_MOVED_SENDS-th refused send the reveal is proved again for the tip
  // by then, since a node that refused one envelope that often may never
  // take it. A refusal surfaces, with nothing asked after it, only once
  // `headMovedMs` has passed since the first proof or on the last send of
  // the `headMovedProofs`-th proof. A send the node refuses because its fee
  // is not the window fee (WINDOW_FEE_REFUSED: the window moved on after the
  // quote) counts as a changed fee: the fee is quoted again and the reveal
  // proved again, within the same FEE_ATTEMPTS as a fee that lapsed while
  // proving. Any other refusal is final. Every
  // proof after the first is of the first proof's input coin (`pinned`), so
  // an endpoint that took a send and still answered with the refusal cannot
  // have the remainder pay the same reveal again.
  //
  // Keep the locally checked hash and input even if the reply is
  // ambiguous. A send the node acknowledges is waited for here until a
  // block holds it (`waitTaken`). When the node lets it go first, as its pool does with a
  // held reveal that fails its check on a new head, that send counts as
  // refused: the same envelope again, or a new proof of the same coin, whose
  // marker is the same, so at most one of them can ever be executed. The
  // result carries the receipt.
  async function revealAndSend(request) {
    // `request.pinned`, when set, is the input coin of a send of this key
    // that may still go through (a step shown Sent or dropped): this send
    // may only spend that same coin, so its marker stops a second payment.
    let pinned = request.pinned ?? null;
    // Proofs whose every send the node refused or let go, and the sends it
    // took and let go, across all proofs.
    let refusedProofs = 0;
    let letGo = 0;
    let feeChanges = 0;
    const started = now();
    const outOfTime = () => now() - started >= headMovedMs;
    attempts: for (;;) {
      if (feeChanges >= FEE_ATTEMPTS) throw new Error("the fee changed every time a proof was ready; try again");
      // A proof for a window that is about to close, or whose fee no longer
      // covers the next block's base fee, would likely lapse: wait for the
      // next window's fee, one poll every `pollMs`. At a window's first block
      // the base fee is b_ref, within the cover limit, so this ends within 3
      // blocks. A fee that still covers the next block is also taken in the
      // window after (spec 07, section 5), so when the chain does not move
      // for `maxPolls` polls only a fee past its cover limit stops the
      // reveal.
      for (let polls = 0; ; polls += 1) {
        const tip = await syncTip();
        const next = await feeForNextBlock(tip, headerAt);
        if (!next.wait) break;
        if (polls >= maxPolls) {
          if (nextBaseFee(tip) > next.coverLimit) {
            throw new Error(`the chain has not reached block ${tip.number + 1} yet; refresh later`);
          }
          break;
        }
        progress("waiting for the next fee window");
        await sleep(pollMs);
      }
      const scan = await scanKey(request.key);
      let args = null;
      let failure = null;
      try {
        args = await revealArgs(scan, request, pinned);
        // A coin of a later coin tree than tree 0 also keeps its tree index.
        const { treeIndex = 0 } = keyStatus(scan.found).current;
        pinned ??= { ...(treeIndex > 0 ? { treeIndex } : {}), number: args.number, position: args.position, amount: args.amount };
      } catch (err) {
        failure = err;
      }
      let proved = null;
      if (args) {
        progress("proving in the background worker");
        try {
          // A coin of a test node's smaller tree carries that node's stub
          // proof (TEST_DEPTH_REVEAL).
          const op = treeDepth !== TREE_DEPTH ? "proveTestDepth" : "prove";
          proved = await prover.request(op, args, (stage) =>
            progress(stage === "proving" ? "proving in the background worker" : stage),
          );
        } catch (err) {
          failure = err;
        }
      }
      // The proof may have taken long enough for another spend or a
      // fork. Recheck every new receipt on the public network before a
      // send or retry. Keep the exact input and the branch it was proved
      // on, even if the same key can now open a different remainder.
      let reviewed = scan.chain.tip;
      const beforeSend = async () => {
        const tip = await syncTip();
        if (!scan.chain.hc.network.coinProofs) return tip;
        if (headerChain !== scan.chain.hc) throw new ChainRefused("the selected network changed; refresh before sending");
        if (equalBytes(tip.hash, reviewed.hash)) return tip;
        const next = await scanKey(request.key, 0, scan.chain.hc);
        if (next.chain.tip.number < reviewed.number ||
            !equalBytes((await headerAt(reviewed.number)).hash, reviewed.hash)) {
          throw new ChainRefused("the block used for this reveal was replaced; refresh before sending");
        }
        const current = keyStatus(next.found).current;
        if (pinned && (!current || !sameCoin(pinned, current))) {
          throw new ChainRefused("the input to this reveal changed or was spent; refresh before sending");
        }
        reviewed = next.chain.tip;
        return reviewed;
      };
      let tip = await beforeSend();
      if (!(await feeStillAccepted(scan.fee, tip, headerAt))) {
        feeChanges += 1;
        continue;
      }
      if (failure) throw failure;
      progress("sending the reveal");
      const hash = toHex(proved.txHash);
      const { chainId } = args;
      const sent = () => request.onSent?.({ hash, chainId, fee: scan.fee, remainder: proved.remainder, coin: pinned });
      for (let sends = 1; ; sends += 1) {
        if (scan.chain.hc.network.coinProofs && tip.number - scan.chain.hc.startHeight >= CHECKPOINT_WINDOW) {
          throw new Error("reload the page for a recent checkpoint before revealing");
        }
        let answer;
        let refusal = null;
        try {
          answer = await rpc.call("eth_sendRawTransaction", [toHex(proved.envelope)]);
        } catch (err) {
          if (isWindowFeeRefused(err)) {
            feeChanges += 1;
            progress("the fee window changed; proving again with its fee");
            continue attempts;
          }
          if (!isHeadMoved(err)) {
            sent();
            throw err;
          }
          refusal = err;
        }
        if (!refusal) {
          sent();
          if (String(answer).toLowerCase() !== hash) throw new Error("the endpoint returned another transaction hash");
          progress("waiting for a block");
          const receipt = await waitTaken(hash, tip.number);
          if (receipt) {
            return { hash, chainId, commitment: proved.remainder.commitment, raw: proved.envelope, sentAfter: tip.number, receipt };
          }
          letGo += 1;
        }
        const giveUp = () =>
          refusal ?? new Error(`the node took the reveal and let it go before a block held it, ${letGo} times; nothing was spent; try again`);
        if (outOfTime()) throw giveUp();
        if (sends >= HEAD_MOVED_SENDS) {
          refusedProofs += 1;
          if (refusedProofs >= headMovedProofs) throw giveUp();
          progress(
            refusal
              ? "the node kept refusing this proof; proving again for its new tip"
              : "the node kept letting this proof go; proving again for its new tip",
          );
          continue attempts;
        }
        progress(refusal ? "the node's chain moved on; sending again" : "the node let the reveal go; sending again");
        await sleep(resendMs);
        tip = await beforeSend();
        if (!(await feeStillAccepted(scan.fee, tip, headerAt))) {
          feeChanges += 1;
          continue attempts;
        }
        if (tip.number - scan.chain.settled > STALE_ROOT_DEPTH && refusedProofs + 1 < headMovedProofs) {
          refusedProofs += 1;
          progress("the proof's tree state is far below the node's tip; proving again for its new tip");
          continue attempts;
        }
        progress("sending the reveal again");
      }
    }
  }

  // Connects the wallet of connector `c` (wallet-connect.mjs): its account's
  // address, as the wallet gives it, then its balance from the endpoint.
  async function connectWallet(c) {
    if (!c || typeof c.connect !== "function" || typeof c.signTransaction !== "function") {
      throw new Error("not a wallet connector");
    }
    asking = c;
    state.walletAsking = true;
    emit();
    let answer;
    try {
      answer = await c.connect();
    } finally {
      stopAsking(c);
    }
    const address = String((answer && answer.address) || "");
    if (!/^0x[0-9a-fA-F]{40}$/.test(address)) throw new Error("the wallet answered without an account address");
    const previous = connector;
    connector = c;
    state.wallet = { id: c.id ?? null, name: c.name ?? null, address: address.toLowerCase(), balance: null };
    emit();
    if (previous && previous !== c) forget(previous);
    await readBalance();
    return state.wallet;
  }

  // The wallet `c` no longer waits on the user; the next emit says so.
  function stopAsking(c) {
    if (asking !== c) return;
    asking = null;
    state.walletAsking = false;
  }

  // Lets a connector go; a wallet that fails to let go is gone all the same.
  function forget(c) {
    try {
      if (typeof c.disconnect === "function") Promise.resolve(c.disconnect()).catch(() => {});
    } catch {
      // Nothing to do: the page no longer uses it.
    }
  }

  async function readBalance() {
    const w = state.wallet;
    if (!w) return null;
    const balance = quantity(await rpc.call("eth_getBalance", [w.address, "latest"]));
    // The wallet may have been disconnected meanwhile.
    if (state.wallet !== w) return null;
    w.balance = balance;
    emit();
    return w.balance;
  }

  // Has the connected wallet sign an account transaction (type 0x52) from
  // its account, then sends it: the nonce, fee and gas from the endpoint,
  // the genesis hash from this build's entry for the network (the signature
  // binds the chain), the base fee from the endpoint's header of block `at`,
  // its tip when the send began. That header is not checked against the
  // page's header chain: sending needs none of it, a wrong base fee can
  // only cost at most what the caps below allow or leave the commit
  // unmined, and whether a block holds the commit is checked afterwards
  // through the verified header chain. The wallet asks the user to approve
  // it. Check the signed bytes against the page's own copy before sending.
  async function sendFromWallet({ chainId, to, value, data, at }, requireCurrent) {
    if (!connector || !state.wallet) throw new Error("connect a wallet first");
    const signer = connector;
    const wallet = state.wallet;
    const from = wallet.address;
    const checkConnection = () => {
      requireCurrent();
      if (connector !== signer || state.wallet !== wallet || wallet.address !== from) {
        throw new Error("The connected account changed. The page did not send the payment.");
      }
    };
    checkConnection();
    const network = networkOf(await networks, chainId);
    if (!network) throw new ChainRefused(noPinMessage(chainId));
    const genesis = fromHex(network.genesisHash, 32);
    const nonce = quantity(await rpc.call("eth_getTransactionCount", [from, "pending"]));
    if (nonce >= (1n << 64n) - 1n) {
      throw new Error("The account nonce is out of range. The page did not request a signature.");
    }
    const { header: tip } = await fetchHeader(at);
    // The endpoint's priority fee, at most PRIORITY_FEE_CAP.
    const asked = quantity(await rpc.call("eth_maxPriorityFeePerGas"));
    const priority = asked < PRIORITY_FEE_CAP ? asked : PRIORITY_FEE_CAP;
    const maxFee = 2n * nextBaseFee(tip) + priority;
    const call = { from, to, value: toQuantity(value), data: toHex(data) };
    const gasLimit = quantity(await rpc.call("eth_estimateGas", [call])) + ACCOUNT_EXTRA_GAS;
    if (gasLimit > COMMIT_GAS_CAP) {
      throw new Error(`the endpoint asks for ${gasLimit} gas for the commit, more than the ${COMMIT_GAS_CAP} the app signs`);
    }
    if (gasLimit * maxFee > maxCommitFee) {
      throw new Error(
        `the commit's gas could cost up to ${formatGhost(gasLimit * maxFee)} SPECTER at the endpoint's fees, more than the ${formatGhost(maxCommitFee)} SPECTER the app signs`,
      );
    }
    const balance = await readBalance();
    if (balance === null || connector !== signer) throw new Error("connect a wallet first");
    if (balance < value + gasLimit * maxFee) {
      throw new Error(`the wallet holds ${formatGhost(balance)} SPECTER, less than the amount and the most the gas can cost`);
    }
    const fields = {
      chainId,
      genesis,
      nonce,
      maxPriorityFeePerGas: priority,
      maxFeePerGas: maxFee,
      gasLimit,
      to: fromHex(to, 20),
      value,
      data,
    };
    checkConnection();
    asking = signer;
    state.walletAsking = true;
    progress(WALLET_APPROVAL);
    let signed;
    try {
      // A connector may hold on to its arguments or reuse their buffers.
      // Keep the request for verification separate from those buffers.
      checkConnection();
      signed = await signer.signTransaction({
        ...fields,
        genesis: new Uint8Array(genesis),
        to: new Uint8Array(fields.to),
        data: new Uint8Array(data),
      });
    } catch (err) {
      // Turned down in the wallet, or the wallet failed to sign: either way
      // nothing is sent.
      if (isWalletRejection(err)) throw new WalletRejected("the transaction");
      throw new WalletSignFailed(err);
    } finally {
      stopAsking(signer);
    }
    checkConnection();
    const { sender, txHash: reported, envelope: reply } = signed ?? {};
    if (!(sender instanceof Uint8Array) || !(reported instanceof Uint8Array) || !(reply instanceof Uint8Array)) {
      throw new Error("the wallet answered without a signed transaction; nothing was sent");
    }
    if (sender.length !== 20 || toHex(sender) !== from) {
      throw new Error("the signed transaction is not from the wallet's account; nothing was sent");
    }
    if (reported.length !== 32 || !reply.length || reply.length > MAX_SIGNED_COMMIT_BYTES) {
      throw new Error("The signed payment has an unexpected size. The page did not send it.");
    }
    // Take one snapshot. The signer still owns the original array while
    // the worker is checking it and while the page updates its progress.
    const envelope = new Uint8Array(reply);
    const raw = toHex(envelope);
    const txHash = toHex(reported);
    progress("checking the signed commit");
    let checked;
    try {
      checked = await prover.request("verifyCommitPayment", { fields, sender: fromHex(from, 20), envelope });
    } catch {
      throw new Error("The signed payment could not be verified against this commit. The page did not send it.");
    }
    if (!(checked?.txHash instanceof Uint8Array) || checked.txHash.length !== 32 || toHex(checked.txHash) !== txHash) {
      throw new Error("the wallet's transaction hash is not the hash of its envelope; nothing was sent");
    }
    checkConnection();
    progress("sending the commit");
    checkConnection();
    let answered;
    try {
      answered = await rpc.call("eth_sendRawTransaction", [raw]);
    } catch (err) {
      // A lost reply or an empty pool lookup cannot prove that it is
      // safe to pay again. Some nodes return an error for an accepted
      // account transaction.
      const held = await rpc.call("eth_getTransactionByHash", [txHash]).catch(() => null);
      if (!held) return { txHash, uncertain: err };
      answered = txHash;
    }
    if (String(answered).toLowerCase() !== txHash) {
      return { txHash, uncertain: new Error("the endpoint answered with another transaction's hash") };
    }
    return { txHash, envelope };
  }

  // Retire a spent balance as soon as its action is confirmed. The
  // original input stays pinned until a complete scan has replaced it.
  // This also covers confirmation during a later read-only refresh.
  function forgetSpentBalance(s, record) {
    if (!record.coin || !s.pinned || !sameCoin(s.pinned, record.coin)) return;
    Object.assign(s, {
      status: "pending", current: null, coins: [], amountMatches: null,
      fee: null, smallestCoin: null, available: 0n, tip: null, cover: null, wait: null,
    });
  }

  function refuseBalance(s, err) {
    Object.assign(s, {
      status: "refused",
      refusal: err.message,
      coins: [],
      current: null,
      amountMatches: null,
      cover: null,
      wait: null,
      tip: null,
      fee: null,
      smallestCoin: null,
      available: 0n,
    });
  }

  async function refreshSummon() {
    const s = state.summon;
    let scan;
    try {
      scan = await scanKey(s.key);
    } catch (err) {
      // A public scan with missing evidence cannot retain an earlier
      // balance. A transport failure alone says nothing about the chain.
      if (err instanceof ChainRefused || headerChain?.network.coinProofs) {
        if (err instanceof ChainRefused) withdrawPublicInclusions();
        refuseBalance(s, err);
        emit();
      }
      throw err;
    }
    // Do not release a pinned input against an earlier snapshot, an
    // unrelated history, or one which still reports that input unspent.
    const confirmed = [s.lastReveal, s.claim].filter((r) => r?.stage === "done");
    for (const r of confirmed) {
      if (r.chainId !== scan.chain.chainId || r.block > scan.chain.tip.number ||
          !equalBytes((await headerAt(r.block)).hash, r.blockHash) ||
          scan.found.some((c) => sameCoin(c, r.coin) && !c.spent)) {
        throw new Error("the balance does not reflect the confirmed transaction; check again");
      }
    }
    const { status, current } = keyStatus(scan.found);
    const { fee } = scan;
    const next = { refusal: null };
    next.coins = scan.found.map(({ number, amount, treeIndex, position, spent }) => ({ number, amount, treeIndex, position, spent }));
    next.status = status;
    next.current = current
      ? { number: current.number, amount: current.amount, treeIndex: current.treeIndex, position: current.position }
      : null;
    next.fee = fee;
    // A coin below this could not be summoned again for long at this fee:
    // the level of the page's warning for a partial Summon's remainder.
    next.smallestCoin = MIN_VANISH_FEES * fee;
    next.available = current && current.amount > fee ? current.amount - fee : 0n;
    next.tip = scan.chain.tip.number;
    // How many commits in the receipts the page checked are of the coin's
    // amount, the key's own commit included: a full Summon publishes
    // `out + fee`, which is that amount (null with no coin).
    next.amountMatches = current ? (scan.commitsByAmount.get(current.amount) ?? 0) : null;
    // What a reveal now would prove against, as information: the block and
    // how many coins its tree covers, or why the app waits. The rule is
    // asked for every key, a coin or not.
    next.cover = null;
    next.wait = null;
    if (current) {
      try {
        const plan = await planReveal(prover, scan, current);
        next.cover = { height: plan.height, covers: plan.covers, total: scan.trees[current.treeIndex ?? 0].count };
      } catch (err) {
        if (!(err instanceof WaitError)) throw err;
        next.wait = { message: err.message, from: err.from };
      }
    }
    await askRuleForDecoy(prover, scan);
    Object.assign(s, next);
    if (s.pinned && confirmed.some((r) => sameCoin(s.pinned, r.coin))) {
      s.pinned = null;
    }
    emit();
    return s;
  }

  // Waits (`wait`) for the first block that holds a Sent step's transaction
  // and marks `record` Done in it, or dropped when a reorganisation took it
  // out first. `commitment` is the transaction's new leaf, which a later
  // recheck looks for in the chain.
  async function settle(record, what, commitment, wait) {
    record.commitment = commitment;
    try {
      const receipt = await wait();
      record.stage = "done";
      record.block = receipt.blockNumber;
      record.blockHash = receipt.blockHash;
      if (!ownSent.includes(record)) ownSent.push(record);
      return receipt;
    } catch (err) {
      if (err instanceof DroppedError) {
        record.stage = "dropped";
        record.dropped = droppedMessage(what, err.block);
      }
      throw err;
    }
  }

  async function settleSummon(s, record, what, commitment, wait) {
    const receipt = await settle(record, what, commitment, wait);
    forgetSpentBalance(s, record);
    return receipt;
  }

  async function recheckSummon(s) {
    for (const [record, what] of [
      [s.lastReveal, "reveal"],
      [s.claim, "claim"],
    ]) {
      let was;
      try {
        was = await recheckDone(record, what);
      } finally {
        // A replaced block can leave the outcome unresolved. Keep the
        // original input pinned even if reading the replacement failed.
        if (record?.stage === "dropped" || record?.stage === "sent") s.pinned ??= record.coin;
      }
      if (was === null) continue;
      if (record.stage === "done") forgetSpentBalance(s, record);
    }
  }

  function saveCheckStep(holder) {
    if (!holder || holder.stage !== "shown") throw new Error("show the key first");
    holder.groups = pickGroups(random);
    holder.wrong = [];
    holder.stage = "check";
    emit();
    return holder.groups;
  }

  // The save check stays on the key's words, whichever view is shown.
  function requireCheck(holder, answers) {
    if (!holder || holder.stage !== "check") throw new Error("the save check has not started");
    const wrong = wrongWords(holder.key, holder.groups, answers);
    holder.wrong = wrong;
    emit();
    return wrong;
  }

  const viewRequests = new WeakMap();

  // Shows the key of Vanish or Claim (`holder`) as its words or as its digit
  // view, 21 groups of four digits, which the worker writes from the words.
  // The digits are dropped with the key.
  async function keyView(holder, view) {
    if (!holder || !holder.key || (holder.stage !== "shown" && holder.stage !== "check")) {
      throw new Error("show the key first");
    }
    if (view !== "words" && view !== "digits") throw new Error("a key is shown as words or as digits");
    const request = Symbol();
    viewRequests.set(holder, request);
    if (view === "digits" && !holder.digits) {
      let result;
      try {
        result = await prover.request("keyDigits", { key: holder.key });
      } catch (err) {
        if (viewRequests.get(holder) !== request) return null;
        throw err;
      }
      if (viewRequests.get(holder) !== request) return null;
      holder.digits = result.digits;
    }
    holder.view = view;
    emit();
    return view === "digits" ? holder.digits : holder.key;
  }

  // Only the first public commit in a cold session can borrow the
  // worker this way. Never replace an existing checked chain, expose a
  // confirmation, touch the wallet, or write to storage during backup.
  function stopPreparation() {
    const work = preparation;
    preparation = null;
    work?.controller.abort();
  }

  async function prepareHeaders(work) {
    const network = networkOf(await networks, PUBLIC_CHAIN_ID);
    if (!network?.coinProofs || !network.pin) return;
    const { height, hash } = network.pin;
    // A returning visitor already has a path that avoids old seals.
    work.check();
    if (headerStore && (await headerStore.load(`${PUBLIC_CHAIN_ID}:${hash.toLowerCase()}`))?.length) return;
    work.check();
    const read = (url, init) => {
      work.check();
      const signal = AbortSignal.any([init.signal, work.controller.signal]);
      return fetch(url, { ...init, signal });
    };
    const readers = PUBLIC_ENDPOINTS.map((url) => createRpc(url, { fetch: read, timeoutMs: SOURCE_TIMEOUT }));
    const reader = readers[PUBLIC_ENDPOINTS.indexOf(work.url)];
    work.reader = reader;
    const ids = await Promise.all(readers.map((r) => r.call("eth_chainId", [], 4096)));
    if (ids.some((id) => quantity(id) !== PUBLIC_CHAIN_ID)) return;
    const top = Number(quantity(await reader.call("eth_blockNumber", [], 4096)));
    if (!Number.isSafeInteger(top) || top <= height || top - height >= CHECKPOINT_WINDOW) return;
    const last = Math.min(top, height + PREPARE_HEADERS);

    // This is only permission to spend work checking a bounded, linked
    // prefix. Both built-in sources must serve the same end header. The
    // ordinary current-head and work checks still run on submission.
    const ends = await Promise.all(readers.map((r) => fetchHeader(last, r)));
    if (new Set(readers.map((r) => new URL(r.url).origin)).size < 2 ||
        ends.some(({ header, rlp }) => !equalBytes(keccak256(rlp), header.hash) ||
          !equalBytes(header.hash, ends[0].header.hash))) return;
    const hc = await chainFor(PUBLIC_CHAIN_ID, work);
    work.check();
    const earlier = last === height + 1 ? [] : await reader.historicalHeaders(height + 1, last - height - 1);
    work.check();
    const prefix = earlier.map((raw, i) => parseRequestedHeader(raw, height + i + 1));
    prefix.push(ends[0]);
    let parent = hc.startHeader;
    for (const { header, rlp } of prefix) {
      if (!equalBytes(header.parentHash, parent.hash) || !equalBytes(keccak256(rlp), header.hash)) return;
      parent = header;
    }

    // Only a completed seal can advance this private prefix. With the
    // original worker there is no second proof engine or copied cache.
    for (const { header, rlp, record } of prefix) {
      work.check();
      work.checking = true;
      const added = await prover.request("chainAdd", { now: clock(), headers: [{ hash: header.hash, rlp }] });
      work.checking = false;
      work.check();
      if (added.refused || added.adopted !== 1 || added.removed > 0n) return;
      hc.known.set(record.hash, { ...header, rlpHex: toHex(rlp) });
      hc.records.set(record.hash, record);
      // As with loadSaved, bound the next download by the checked prefix.
      // Only syncTip can establish a confirmed view.
      hc.lastTip = header.number;
      if (work.finish) break;
    }
    work.chain = hc;
  }

  function prepareVanishHeaders() {
    if (preparation) return preparation.done;
    if (state.busy || state.vanish?.stage !== "shown" || !connector || headerChain || state.chainRefused ||
        !PUBLIC_ENDPOINTS.includes(rpc.url) || !globalThis.AbortSignal?.any) return;
    const source = rpc;
    const work = {
      controller: new AbortController(),
      url: rpc.url,
      check() {
        if (preparation !== work || headerChain || source !== rpc || rpc.url !== work.url) throw new Error("cancelled");
      },
    };
    preparation = work;
    // Failure only discards this optimization. Never treat it as evidence
    // for or against the chain. Approval always has its own fresh sync.
    work.done = prepareHeaders(work).catch(() => {}).finally(() => {
      work.checking = false;
      work.controller.abort();
    });
    return work.done;
  }

  async function takePreparation(network, chainId) {
    const work = preparation;
    if (!work) return;
    if (work.checking) {
      work.finish = true;
      // Either completion or cancellation releases the foreground.
      await new Promise((resolve) => work.controller.signal.addEventListener("abort", resolve, { once: true }));
    }
    invalidateLostChain();
    if (preparation !== work) return;
    const hc = work.chain;
    if (!headerChain && hc && hc.network === network && hc.chainId === chainId && hc.endpoint === rpc.url &&
        hc.startHeight === network.pin?.height && toHex(hc.startHeader.hash) === network.pin.hash.toLowerCase()) {
      headerChain = hc;
    }
    stopPreparation();
  }

  // The key leaves the holder: its words and its digit view.
  function dropKey(holder) {
    viewRequests.delete(holder);
    holder.key = null;
    holder.digits = null;
    holder.view = "words";
  }

  return {
    state,

    prepareVanishHeaders,

    setEndpoint(text) {
      if (state.busy) throw new Error("wait until the current step is done");
      stopPreparation();
      rpc = createRpc(text, { fetch });
      previousScan = null;
      if (headerChain) headerChain.checkedPages = null;
      state.endpoint = rpc.url;
      // The page's header chain stays: a new endpoint's chain is checked
      // against it, and the heavier one is kept.
      state.chainRefused = null;
      emit();
      return state.endpoint;
    },

    // With no endpoint typed and no Ghost node on this computer: uses the
    // first of `endpoints` (the public test nodes, in order) whose
    // eth_chainId is the public test network's within a short time, keeping
    // the ones after it to move to, once each, if it stops answering. Returns
    // its URL, or null when none answers or an endpoint was typed (set with
    // setEndpoint) meanwhile, which is never replaced. It does not wait for
    // a running step: no Ghost node answered, so that step's requests are
    // failing anyway, and every answer of the new node is checked as any is.
    async usePublicNode(endpoints = PUBLIC_ENDPOINTS) {
      const asked = rpc;
      const list = endpoints.map(validateEndpoint);
      for (let i = 0; i < list.length; i++) {
        if (rpc !== asked) return null;
        if (!(await answersChain(fetch, list[i]))) continue;
        if (rpc !== asked) return null;
        const chosen = createRpc(list[i], {
          fetch,
          fallbacks: list.slice(i + 1),
          // The node in use stopped answering and the next one does: the
          // page shows it, and its chain is checked against the page's
          // header chain as a new endpoint's is.
          onMove: (url) => {
            if (rpc !== chosen) return;
            stopPreparation();
            previousScan = null;
            if (headerChain) headerChain.checkedPages = null;
            state.endpoint = url;
            state.chainRefused = null;
            emit();
          },
        });
        stopPreparation();
        rpc = chosen;
        previousScan = null;
        if (headerChain) headerChain.checkedPages = null;
        state.endpoint = rpc.url;
        state.chainRefused = null;
        emit();
        return state.endpoint;
      }
      return null;
    },

    setCommitEntry(text) {
      const address = parseAddress(text);
      if (address === ZERO_ADDRESS) throw new Error("the commit entry cannot be the zero address: the value would be burned");
      stopPreparation();
      state.commitEntry = address;
      emit();
      return state.commitEntry;
    },

    // Connects the wallet of `c`, a connector of wallet-connect.mjs, in
    // place of any connected before. Returns its account's address.
    walletConnect(c) {
      stopPreparation();
      return run("connecting the wallet", async () => (await connectWallet(c)).address);
    },

    // Brings the waiting wallet's window to the front (the connector's
    // optional show(), as popup-wallet.mjs has), from the user's click.
    // True when a wallet waits and could show itself.
    walletShow() {
      const c = asking;
      if (!c || typeof c.show !== "function") return false;
      return Boolean(c.show());
    },

    walletRefresh() {
      return run("reading the wallet's balance", readBalance);
    },

    // Lets the connected wallet go; the next Vanish needs a wallet again.
    walletDisconnect() {
      if (state.busy) throw new Error(`wait until "${state.busy}" is done`);
      stopPreparation();
      const c = connector;
      connector = null;
      state.wallet = null;
      emit();
      if (c) forget(c);
    },

    // A fresh receive address of the connected wallet, one that never sent
    // or received anything, for a Summon to pay (the connector's optional
    // newReceiveAddress, wallet-connect.mjs), lower case. Null when no wallet
    // is connected, when the wallet has no such request (the connector has
    // no newReceiveAddress, answers null, or the wallet answers "method not
    // found", -32601) or when another wallet was connected meanwhile. The
    // wallet hands out a new address each time; nothing is stored here.
    async newReceiveAddress() {
      const c = connector;
      if (!c || !state.wallet || typeof c.newReceiveAddress !== "function") return null;
      let answer;
      try {
        answer = await c.newReceiveAddress();
      } catch (err) {
        if (err && err.code === METHOD_NOT_FOUND) return null;
        throw err;
      }
      if (connector !== c || answer == null) return null;
      const text = typeof answer === "string" ? answer : answer.address;
      if (!/^0x[0-9a-fA-F]{40}$/.test(String(text))) throw new Error("the wallet answered without a receive address");
      const address = parseAddress(text);
      if (address === ZERO_ADDRESS) throw new Error("the wallet answered with the zero address");
      return address;
    },

    // Vanish, step 1: a new key of 24 words for `amountText` GHOST, shown
    // to the user to write down; copying it or downloading its image is a
    // convenience beside that, never the only backup.
    vanishStart(amountText) {
      return run("creating a key", async () => {
        stopPreparation();
        if (!connector) throw new Error("connect a wallet first");
        const amount = parseGhost(amountText);
        if (amount === 0n) throw new Error("enter an amount above zero");
        const { key } = await prover.request("newKey");
        state.vanish = {
          stage: "shown",
          key,
          view: "words",
          digits: null,
          amount,
          groups: null,
          wrong: [],
          txHash: null,
          block: null,
        };
        return key;
      });
    },

    // The smallest Vanish the page sends now (chain.mjs, minVanishFor), from
    // the endpoint's tip header as the commit send reads it: one header,
    // unchecked, and no header chain. A wrong base fee there only moves
    // this advice; nothing is sent on it.
    async minVanish() {
      const { header } = await fetchHeader("latest");
      return minVanishFor(header);
    },

    // Vanish: the new key shown as its words or as its digit view.
    vanishView(view) {
      return keyView(state.vanish, view);
    },

    // Vanish, step 2: the user says the key is saved; three words to re-type.
    vanishSaved() {
      return saveCheckStep(state.vanish);
    },

    // Vanish, step 3: the re-typed words. Nothing is sent unless all match
    // and the wallet approves the commit. Turned down there (WalletRejected)
    // or failing to sign (WalletSignFailed), nothing is sent and the step
    // stays as it was; the page drops the key after a rejection.
    vanishCheck(answers) {
      return run("sending the commit", async () => {
        const v = state.vanish;
        const wrong = requireCheck(v, answers);
        if (wrong.length > 0) return { ok: false, wrong };
        if (!connector) throw new Error("connect a wallet first");
        const source = rpc;
        const to = state.commitEntry;
        const value = v.amount;
        const requireCurrent = () => {
          if (state.vanish !== v || rpc !== source || state.commitEntry !== to || v.amount !== value) {
            throw new Error("The commit was cancelled or changed. The page did not send the payment.");
          }
        };
        const chainId = quantity(await rpc.call("eth_chainId"));
        progress("building the commit");
        // A public payment must still have a usable confirmation path.
        // Check it before asking a wallet to sign. Warm sessions verify
        // only headers above the locally saved tip.
        const active = networkOf(await networks, chainId);
        if (preparation) await takePreparation(active, chainId);
        requireCurrent();
        let sentAfter;
        if (active?.coinProofs) {
          try {
            const tip = await syncTip(await chainFor(chainId));
            sentAfter = tip.number;
            if (sentAfter - active.pin.height >= CHECKPOINT_WINDOW) throw new ChainRefused(RELOAD_PIN);
          } catch (err) {
            if (err instanceof ChainRefused) throw new ChainRefused(`${err.message}; nothing was sent`);
            throw err;
          }
        } else {
          if (state.chainRefused) await syncTip();
          sentAfter = Number(quantity(await rpc.call("eth_blockNumber")));
        }
        // Version 0x0003: the worker draws the coin's salt from its secure
        // random source and the payload carries it beside F, then the
        // 380-byte note and the key's lookup tag (446 bytes).
        const commit = await prover.request("commit", { chainId, amount: v.amount, key: v.key });
        const version = commit.payload.subarray(0, 2);
        if (commit.payload.length !== COMMIT_DATA_BYTES || version[0] !== COMMIT_DATA_VERSION[0] || version[1] !== COMMIT_DATA_VERSION[1]) {
          throw new Error(`the commit is not ${COMMIT_DATA_BYTES} bytes of version 3; nothing was sent`);
        }
        const from = state.wallet && state.wallet.address;
        const { txHash, envelope, uncertain } = await sendFromWallet({ chainId, to, value, data: commit.payload, at: sentAfter }, requireCurrent);
        // sendFromWallet sends only what the account `from` signed.
        if (!state.vanishedFrom.includes(from)) state.vanishedFrom.push(from);
        // Keep the local identifier even if the reply was lost. The
        // holder saved the key. The page no longer needs the words.
        dropKey(v);
        v.stage = "sent";
        v.txHash = txHash;
        v.chainId = chainId;
        v.commitment = commit.commitment;
        emit();
        if (uncertain) throw uncertain;
        progress("waiting for a block");
        const action = { hash: txHash, chainId, commitment: commit.commitment };
        const receipt = await settle(v, "commit", commit.commitment, () => waitSettled(action, envelope, sentAfter));
        await readBalance();
        return { ok: true, txHash, block: receipt.blockNumber };
      });
    },

    // Vanish: whether the commit shown Done is still in the chain; it shows
    // dropped, with the reason, when a reorganisation took it out. A commit
    // still shown Sent (its wait for a block gave up, or a step of it did
    // not answer in time) is asked about again: Done once the chain holds
    // its exact transaction and successful receipt, Sent otherwise.
    vanishRecheck() {
      return run("checking the commit", async () => {
        const v = state.vanish;
        if (!v || !["sent", "done", "dropped"].includes(v.stage) || (v.stage === "sent" && !v.commitment)) {
          throw new Error("no commit is shown Sent or Done");
        }
        await recheckDone(state.vanish, "commit");
        return state.vanish;
      });
    },

    vanishCancel() {
      viewRequests.delete(state.vanish);
      stopPreparation();
      state.vanish = null;
      emit();
    },

    // Summon: enter any valid key: its 24 words, in any case, separated by
    // spaces or hyphens, or its digit view of 21 groups. Digits of any other
    // count, the 12 or 24 groups of the old digit keys among them, are
    // refused. The worker checks the
    // key's check before anything is derived; a key that fails is refused
    // with a message that names a position at most, never a word or digit.
    summonOpen(keyText) {
      return run("opening the key", async () => {
        const key = normalKey(keyText);
        const { format, groups } = await prover.request("checkKey", { key });
        previousScan = null;
        state.summon = {
          key,
          format,
          groups,
          status: "scanning",
          coins: [],
          current: null,
          amountMatches: null,
          cover: null,
          wait: null,
          claim: null,
          lastReveal: null,
          pinned: null,
        };
        return refreshSummon();
      });
    },

    summonRefresh() {
      return run("reading the key's coins", async () => {
        if (!state.summon) throw new Error("enter a key first");
        // A reveal or claim shown Sent or Done is asked about again: a
        // reorganisation since can have dropped its block. The scan then
        // shows the coin unspent again, so it can be sent again, pinned to
        // that coin.
        await recheckSummon(state.summon);
        return refreshSummon();
      });
    },

    // Summon: reveal `amount` GHOST of the current coin to `recipient`; the
    // rest, minus the fee, stays under the same key.
    summonReveal({ amount, recipient, maxFee = maxRevealFee }) {
      return run("revealing", async () => {
        const s = state.summon;
        if (!s || !s.current) throw new Error("this key holds no coin to reveal");
        if (typeof maxFee !== "bigint" || maxFee < 0n) throw new Error("enter a valid maximum reveal fee");
        const out = parseGhost(amount);
        if (out === 0n) throw new Error("enter an amount above zero");
        const to = parseAddress(recipient);
        // A reveal credits its recipient, and nobody can spend what the zero
        // address is credited.
        if (to === ZERO_ADDRESS) throw new Error("the zero address cannot receive a reveal: the amount would be lost");
        // Shown Sent, with the amount and hash, as soon as the node takes it.
        // From then on its input coin is pinned until it is Done.
        const onSent = ({ hash, chainId, fee, remainder, coin }) => {
          s.pinned = coin;
          s.lastReveal = {
            stage: "sent",
            txHash: hash,
            chainId,
            out,
            recipient: to,
            fee,
            block: null,
            dropped: null,
            coin,
            commitment: remainder.commitment,
          };
          emit();
        };
        // The same wait for every key (settleFirst); while the coin's block
        // is not yet 2 deep the page shows its plain line.
        await settleFirst(s.wait ? s.wait.message : "waiting for the chain to move on");
        const sent = await revealAndSend({ key: s.key, kind: "partial", out, recipient: to, maxFee, onSent, pinned: s.pinned });
        progress("checking the block");
        await settleSummon(s, s.lastReveal, "reveal", sent.commitment, () =>
          waitSettled(sent, sent.raw, sent.sentAfter, sent.receipt),
        );
        await refreshSummon();
        if (s.lastReveal.stage !== "done") throw new Error("the reveal's block changed; check again");
        return s.lastReveal;
      });
    },

    // Claim, step 1: a new key of 24 words for the remaining value, to be
    // saved first.
    claimStart() {
      return run("creating a key", async () => {
        const s = state.summon;
        if (!s || !s.current) throw new Error("this key holds no coin to claim");
        if (s.fee !== null && s.fee > maxRevealFee) {
          throw new Error(`the reveal fee of ${formatGhost(s.fee)} SPECTER is more than the ${formatGhost(maxRevealFee)} SPECTER the app allows`);
        }
        const { key } = await prover.request("newKey");
        s.claim = {
          stage: "shown",
          key,
          view: "words",
          digits: null,
          groups: null,
          wrong: [],
          txHash: null,
          block: null,
          amount: null,
        };
        return key;
      });
    },

    // Claim: the new key shown as its words or as its digit view.
    claimView(view) {
      return keyView(state.summon && state.summon.claim, view);
    },

    claimSaved() {
      return saveCheckStep(state.summon && state.summon.claim);
    },

    // Claim, step 3: with three of the new key's words re-typed, move the coin's
    // value minus the fee to the new key, and wait for its block. The old
    // key stays unclaimed until the chain shows the new key's coin.
    claimCheck(answers) {
      return run("claiming", async () => {
        const s = state.summon;
        const c = s && s.claim;
        const wrong = requireCheck(c, answers);
        if (wrong.length > 0) return { ok: false, wrong };
        // Shown Sent, with the amount and hash, as soon as the node takes it.
        // From then on its input coin is pinned until it is Done.
        const onSent = ({ hash, chainId, remainder, coin }) => {
          s.pinned = coin;
          dropKey(c);
          c.stage = "sent";
          c.txHash = hash;
          c.chainId = chainId;
          c.amount = remainder.amount;
          c.coin = coin;
          c.commitment = remainder.commitment;
          emit();
        };
        const sent = await revealAndSend({ key: s.key, kind: "claim", out: 0n, newKey: c.key, maxFee: maxRevealFee, onSent, pinned: s.pinned });
        progress("checking the block");
        const receipt = await settleSummon(s, c, "claim", sent.commitment, () =>
          waitSettled(sent, sent.raw, sent.sentAfter, sent.receipt),
        );
        await refreshSummon();
        if (c.stage !== "done") throw new Error("the claim's block changed; check again");
        return { ok: true, txHash: sent.hash, block: receipt.blockNumber, amount: c.amount };
      });
    },

    summonClose() {
      viewRequests.delete(state.summon?.claim);
      previousScan = null;
      state.summon = null;
      emit();
    },
  };
}

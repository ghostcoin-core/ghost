// Wallet RPCs go to the chosen endpoint. For public payment confirmations
// the page also compares public block headers at both configured nodes.

import { fromHex, toQuantity } from "./bytes.mjs";

// The local internal network, the built-in default.
export const DEFAULT_ENDPOINT = "http://127.0.0.1:8545";

// The public test network's nodes, in the order they are tried when no Ghost
// node on this computer answers: the Spark node, then an always-on seed node.
// Each serves the eth, net, web3 and ghost modules and allows requests from
// the hosted page. Nothing a public node says is taken on its word: the
// header chain's seal and difficulty checks and the receipt checks apply to
// it as to any endpoint.
export const PUBLIC_ENDPOINTS = Object.freeze([
  "https://spark-2912.tail11407b.ts.net/ghost-rpc",
  "https://65-21-102-174.sslip.io/ghost-rpc",
]);

// The chain a public node must name (eth_chainId) to be used: the public
// test network, whose start this build pins (header.mjs, NETWORKS).
export const PUBLIC_CHAIN_ID = 6777972n;

// How long a public node has to answer eth_chainId, in milliseconds, before
// the next one is tried.
export const NODE_CHECK_MS = 4000;

// How long any request waits for its answer, in milliseconds. A request that
// hangs (a node gone quiet, or a browser holding it behind a permission
// prompt) fails after this instead of holding the page.
export const REQUEST_TIMEOUT_MS = 30000;

// A bounded run of historical headers. Only the built-in public nodes
// are known to accept this many calls in a single request.
export const HEADER_BATCH = 256;
export const HEADER_LIMIT = 2 * 1024 * 1024;
export const EVIDENCE_BYTES = 16 * 1024 * 1024;
export const MAX_TRANSACTIONS = 4096;
export const TRANSACTION_BATCH = 64;
const RAW_TRANSACTION = "eth_getRawTransactionByBlockHashAndIndex";
const HEADER_RANGE_LIMIT = 26 * 1024 * 1024;

// geth's code for an error a method returned (its rpc package, errcodeDefault).
export const SERVER_ERROR = -32000;

export class RpcError extends Error {
  constructor(message, code, data) {
    super(message);
    this.name = "RpcError";
    this.code = code;
    if (data !== undefined) this.data = data;
  }
}

// A typed endpoint: an http or https URL with no credentials in it.
export function validateEndpoint(text) {
  let url;
  try {
    url = new URL(String(text).trim());
  } catch {
    throw new Error("enter the endpoint as a URL, for example the default");
  }
  if (url.protocol !== "http:" && url.protocol !== "https:") {
    throw new Error("the endpoint must be an http or https URL");
  }
  if (url.username || url.password) throw new Error("the endpoint must not carry a user name or password");
  return url.href;
}

// The eth_chainId request's whole body.
export const CHAIN_ID_BODY = JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_chainId", params: [] });

// Whether the node at `endpoint` names `chainId` as its chain, asked once
// with `fetch`. Never throws: an HTTP error, a JSON-RPC error, a network or
// CORS failure, another chain or no answer within `timeoutMs` is false.
export async function answersChain(fetch, endpoint, { chainId = PUBLIC_CHAIN_ID, timeoutMs = NODE_CHECK_MS } = {}) {
  try {
    const response = await fetch(endpoint, {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: CHAIN_ID_BODY,
      credentials: "omit", redirect: "error", referrerPolicy: "no-referrer",
      cache: "no-store",
      signal: AbortSignal.timeout(timeoutMs),
    });
    if (!response || !response.ok) return false;
    const reply = await response.json();
    if (!reply || typeof reply !== "object" || reply.error != null) return false;
    if (typeof reply.result !== "string" || !/^0x[0-9a-f]{1,16}$/i.test(reply.result)) return false;
    return BigInt(reply.result) === BigInt(chainId);
  } catch {
    return false;
  }
}

// The first of `endpoints` that answers for `chainId`, asked one after the
// other, or null when none does.
export async function pickNode(fetch, endpoints, options = {}) {
  for (const endpoint of endpoints) {
    if (await answersChain(fetch, endpoint, options)) return endpoint;
  }
  return null;
}

// The JSON-RPC client of `endpoint`. Every request gives up after
// `timeoutMs`. `fallbacks` are the nodes to move to, in order, when the one
// in use stops answering: a request that gets no answer (a network failure,
// an HTTP error or no answer in time; a JSON-RPC error is an answer) still
// fails, and the client moves to the next fallback that answers for
// `chainId`, telling `onMove` its URL. Each fallback is tried at most once
// (one pass, no polling). A typed endpoint has none and is never replaced.
export function createRpc(
  endpoint,
  {
    fetch = globalThis.fetch,
    fallbacks = [],
    chainId = PUBLIC_CHAIN_ID,
    timeoutMs = REQUEST_TIMEOUT_MS,
    checkMs = NODE_CHECK_MS,
    onMove = () => {},
  } = {},
) {
  let url = validateEndpoint(endpoint);
  const ahead = fallbacks.map(validateEndpoint);
  let moving = null;
  let id = 0;

  // After `failed` gave no answer: the next fallback that answers, once per
  // failure of the node in use. A failure of a node already left behind, or
  // one while the move is under way, waits for that move only.
  function moveOn(failed) {
    if (!moving && failed === url && ahead.length > 0) {
      moving = (async () => {
        while (ahead.length > 0) {
          const next = ahead.shift();
          if (await answersChain(fetch, next, { chainId, timeoutMs: checkMs })) {
            url = next;
            onMove(url);
            return;
          }
        }
      })().finally(() => {
        moving = null;
      });
    }
    return moving ?? Promise.resolve();
  }

  // Bound decoded transport bytes before parsing a block supplied as
  // evidence. Content-Length alone would miss compressed or chunked data.
  async function limitedJson(response, limit, range) {
    const reader = response.body?.getReader();
    if (!reader) throw new Error("the endpoint supplied no block evidence");
    const decoder = new TextDecoder("utf-8", { fatal: true });
    const parts = [];
    try {
      while (true) {
        const { value, done } = await reader.read();
        if (done) break;
        if (value.length > limit || (range && value.length > range.remaining)) {
          throw new Error("the block evidence exceeds the download limit");
        }
        if (range) range.remaining -= value.length;
        limit -= value.length;
        parts.push(decoder.decode(value, { stream: true }));
      }
      parts.push(decoder.decode());
      return JSON.parse(parts.join(""));
    } catch (err) {
      reader.cancel().catch(() => {});
      throw err;
    } finally {
      reader.releaseLock();
    }
  }

  async function post(payload, limit, range) {
    const body = JSON.stringify(payload);
    const at = url;
    try {
      const response = await fetch(at, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body,
        credentials: "omit", redirect: "error", referrerPolicy: "no-referrer",
        cache: "no-store",
        signal: AbortSignal.timeout(timeoutMs),
      });
      if (!response.ok) throw new RpcError(`the endpoint answered HTTP ${response.status}`, response.status);
      return limit === undefined ? await response.json() : await limitedJson(response, limit, range);
    } catch (err) {
      await moveOn(at);
      throw err;
    }
  }

  function result(reply) {
    if (reply.error) {
      const { message, code, data } = reply.error;
      throw new RpcError(String(message ?? "") || "the endpoint returned an error", Number(code), data);
    }
    return reply.result;
  }

  function request(method, params) {
    return { jsonrpc: "2.0", id: ++id, method, params };
  }

  async function call(method, params = [], limit) {
    return result(await post(request(method, params), limit));
  }

  // A batch can arrive in any order. Check the complete set of ids and
  // exactly one outcome per id before using a result or a size refusal.
  async function ordered(method, params, kind, limit) {
    const requests = params.map((p) => request(method, p));
    const replies = await post(requests, limit);
    if (!Array.isArray(replies) || replies.length !== requests.length) throw new Error("incomplete " + kind + " batch");
    const byId = new Map();
    for (const reply of replies) {
      if (reply?.jsonrpc !== "2.0" || !Number.isSafeInteger(reply.id) ||
          reply.id < requests[0].id || reply.id > requests.at(-1).id || byId.has(reply.id)) {
        throw new Error("unexpected or repeated " + kind + " reply");
      }
      const hasError = Object.hasOwn(reply, "error");
      if (hasError === Object.hasOwn(reply, "result") || (hasError && !reply.error)) {
        throw new Error("invalid " + kind + " reply");
      }
      byId.set(reply.id, reply);
    }
    return requests.map((r) => byId.get(r.id));
  }

  // Only numbered blocks, with a transport bound before JSON decoding.
  // Typed endpoints may not offer batching. Limit in-flight reads there.
  async function historicalHeaders(first, count) {
    if (!Number.isSafeInteger(first) || first < 0 || !Number.isInteger(count) || count < 1 ||
        count > HEADER_BATCH || !Number.isSafeInteger(first + (count - 1))) {
      throw new Error("invalid historical header range");
    }
    const method = "eth_getBlockByNumber";
    const params = Array.from({ length: count }, (_, i) => [`0x${(first + i).toString(16)}`, false]);
    if (!PUBLIC_ENDPOINTS.includes(url)) {
      const headers = [];
      const range = { remaining: HEADER_RANGE_LIMIT };
      for (let i = 0; i < count; i += 8) {
        const group = params.slice(i, i + 8);
        headers.push(...await Promise.all(group.map(async (p) =>
          result(await post(request(method, p), HEADER_LIMIT, range)))));
      }
      return headers;
    }
    const replies = await ordered(method, params, "header", Math.min(count * HEADER_LIMIT, HEADER_RANGE_LIMIT));
    return replies.map(result);
  }

  // Only public slots of one identified block. Never batch a send,
  // a single-payment lookup or a request to a user-specified server.
  async function transactionBatch(hash, slots, remaining) {
    if (!PUBLIC_ENDPOINTS.includes(url) || typeof hash !== "string" || !/^0x[0-9a-f]{64}$/.test(hash) ||
        !Array.isArray(slots) || slots.length < 2 || slots.length > TRANSACTION_BATCH ||
        !Number.isSafeInteger(remaining) || remaining < slots.length || remaining > EVIDENCE_BYTES) {
      throw new Error("invalid transaction batch");
    }
    const params = Array.from(slots, (slot, i) => {
      if (!Number.isInteger(slot) || slot < 0 || slot >= MAX_TRANSACTIONS || (i && slot <= slots[i - 1])) {
        throw new Error("invalid transaction slot");
      }
      return [hash, toQuantity(slot)];
    });
    const replies = await ordered(RAW_TRANSACTION, params, "transaction", remaining * 2 + slots.length * 1024);
    // The node may stop a batch at its response-size limit. Only this
    // explicit read refusal can switch the remainder to single reads.
    const refused = (r) => r.error?.code === -32003 && r.error.message === "response too large";
    const cut = replies.findIndex(refused);
    if (cut < 0) return replies.map(result);
    if (!cut || !replies.slice(cut).every(refused)) throw new Error("inconsistent transaction batch limit");
    return replies.slice(0, cut).map(result);
  }

  return {
    get url() {
      return url;
    },
    call,
    historicalHeaders,
    transactionBatch,
  };
}

// Call after checking the receipt root. A saved local transaction can
// fill at most one position. Every byte counts towards the same limit.
// The worker still verifies the complete ordered list against the
// transaction root and checks the payment and receipt at the same slot.
export async function blockTransactions(rpc, hash, count, local, raw, limit = EVIDENCE_BYTES) {
  if (!Number.isInteger(count) || count < 1 || count > MAX_TRANSACTIONS ||
      !Number.isInteger(local) || local < -1 || local >= count ||
      !Number.isInteger(limit) || limit < count || limit > EVIDENCE_BYTES) {
    throw new Error("invalid transaction evidence range");
  }
  const transactions = new Array(count);
  let left = limit;
  const put = (slot, tx) => {
    if (!(tx instanceof Uint8Array) || !tx.length || tx.length > left) {
      throw new Error("missing or oversized transaction evidence");
    }
    left -= tx.length;
    transactions[slot] = tx;
  };
  if (local >= 0) put(local, raw);
  let grouped = PUBLIC_ENDPOINTS.includes(rpc.url);
  const pending = Array.from({ length: count }, (_, i) => i).filter((i) => i !== local);
  for (let i = 0; i < pending.length;) {
    if (left < pending.length - i) throw new Error("oversized transaction evidence");
    const slots = pending.slice(i, i + (grouped ? TRANSACTION_BATCH : 1));
    const replies = slots.length > 1 ? await rpc.transactionBatch(hash, slots, left) :
      [await rpc.call(RAW_TRANSACTION, [hash, toQuantity(slots[0])], left * 2 + 1024)];
    if (replies.length < 1 || replies.length > slots.length) throw new Error("unexpected transaction count");
    if (replies.length < slots.length) grouped = false;
    for (const hex of replies) {
      put(pending[i], fromHex(hex));
      i++;
    }
  }
  return transactions;
}

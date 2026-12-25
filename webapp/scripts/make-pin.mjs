#!/usr/bin/env node
// Makes the pinned start of a network (header.mjs, NETWORKS) from its nodes,
// or checks one against them.
//
//   node webapp/scripts/make-pin.mjs [--endpoint URL]... [--depth N | --height H] [--out FILE]
//   node webapp/scripts/make-pin.mjs --check [FILE] [--endpoint URL]...
//
// With no --endpoint, use both public nodes. Recompute every header
// hash, parent link, difficulty and total work from genesis, or extend
// a previously authenticated checkpoint supplied via --verified-start.
// --prior is a continuity check only and never skips any verification.
// Before publishing, run the client's native verifier on exactly these
// headers, including every new seal. See docs/webapp.md for the build.
// The pin is 32 blocks below the tip by default.
//
// A verified start must come from the protected publisher or a local
// verification. Never supply one fetched from a node or public website.
//
// Output, on stdout or in FILE: { chainId, hash, height, totalWork, keyBlocks },
// the form header.mjs and the deploy's pin.json hold. --check reads a pin
// (FILE, or this build's own for the network) and fails unless the nodes
// give the same pin at its height.

import { spawnSync } from "node:child_process";
import { readFile, writeFile } from "node:fs/promises";
import { fileURLToPath, pathToFileURL } from "node:url";

import { quantity, toHex, toQuantity } from "../src/bytes.mjs";
import { CHECKPOINT_WINDOW, MAX_TIP_AGE, keccak256 } from "../src/flow.mjs";
import { EPOCH_BLOCKS, NETWORKS, checkpointKeys, networkOf, readHeader, withServedPin } from "../src/header.mjs";
import { PUBLIC_ENDPOINTS } from "../src/rpc.mjs";

export const DEFAULT_DEPTH = 32;
// Headers asked for in one batched request, and requests in flight at once.
const BATCH = 500;
const IN_FLIGHT = 4;
const TRIES = 3;
const U256_MAX = (1n << 256n) - 1n;
const ASERT_RADIX = 1n << 16n;
const MAX_TIMESTAMP = (1n << 63n) - 1n;

function divEuclid(a, b) {
  let q = a / b;
  if (a % b < 0n) q -= 1n;
  return q;
}

// Exact ASERT difficulty rule matching client/src/header_chain.rs required_difficulty.
export function requiredDifficulty(params, genesisTimestamp, height, timestamp) {
  const blockTime = BigInt(params.blockTime);
  const halfLife = BigInt(params.halfLife);
  const startDifficulty = BigInt(params.startDifficulty);
  const minDifficulty = BigInt(params.minDifficulty);
  const maxTarget = U256_MAX / minDifficulty;
  const startTarget = U256_MAX / startDifficulty;
  const schedule = blockTime * BigInt(height);
  const lag = BigInt(timestamp) - BigInt(genesisTimestamp) - schedule;
  const exponent = divEuclid(lag * ASERT_RADIX, halfLife);
  const shifts = exponent >> 16n;
  const frac = exponent & 0xffffn;
  const factor =
    65536n +
    ((195_766_423_245_049n * frac + 971_821_376n * frac * frac + 5127n * frac * frac * frac + (1n << 47n)) >> 48n);
  let target;
  if (shifts >= 256n) {
    target = maxTarget;
  } else {
    const product = startTarget * factor;
    const shift = shifts - 16n;
    const shifted = shift >= 0n ? product << shift : product >> (-shift > 512n ? 512n : -shift);
    target = shifted <= maxTarget ? (shifted < 1n ? 1n : shifted) : maxTarget;
  }
  const diff = U256_MAX / target;
  return diff < minDifficulty ? minDifficulty : diff;
}

// `calls` ([method, params]) sent to `url` as one JSON-RPC batch; their
// results in order. Throws on any error.
async function batchCall(fetch, url, calls) {
  const body = JSON.stringify(calls.map(([method, params], id) => ({ jsonrpc: "2.0", id, method, params })));
  let last;
  for (let attempt = 1; attempt <= TRIES; attempt += 1) {
    try {
      const response = await fetch(url, {
        method: "POST",
        redirect: "error", credentials: "omit",
        headers: { "content-type": "application/json" },
        body,
        signal: AbortSignal.timeout(120_000),
      });
      if (!response.ok) throw new Error(`${url} answered HTTP ${response.status}`);
      const replies = await response.json();
      if (!Array.isArray(replies)) throw new Error(`${url} does not answer batched requests`);
      const byId = new Map(replies.map((r) => [r.id, r]));
      if (byId.size !== calls.length || replies.length !== calls.length) throw new Error("incomplete or duplicate RPC batch");
      return calls.map(([method], id) => {
        const reply = byId.get(id);
        if (!reply) throw new Error(`${url} gave no answer to ${method}`);
        if (reply.error) throw new Error(`${url}: ${method}: ${reply.error.message}`);
        return reply.result;
      });
    } catch (err) {
      last = err;
    }
  }
  throw last;
}

const call = async (fetch, url, method, params = []) => (await batchCall(fetch, url, [[method, params]]))[0];

// The headers of blocks `numbers` from `url`, as the node's JSON.
const headersAt = (fetch, url, numbers) =>
  batchCall(
    fetch,
    url,
    numbers.map((n) => ["eth_getBlockByNumber", [toQuantity(n), false]]),
  );

// Input for client/examples/check_pin.rs. Treat stdout as an attestation
// to the exact end of the checked range, including cumulative work.
export function verifySeals(start, headers, pin, executable = process.env.GHOST_PIN_CHECKER ||
    fileURLToPath(new URL("../../client/target/release/examples/check_pin", import.meta.url))) {
  const hexWork = (p) => BigInt(p.totalWork).toString(16).padStart(64, "0");
  if (headers.length !== pin.height - start.height + 1) throw new Error("incomplete seal check");
  const lines = [
    [start.height, hexWork(start), start.hash.slice(2)].join(" "),
    ...start.keyBlocks.map(([n, hash]) => [n, hash.slice(2)].join(" ")),
    "", ...headers, "",
  ];
  const result = spawnSync(executable, [], { input: lines.join("\n"), encoding: "utf8", maxBuffer: 65536 });
  if (result.error) throw result.error;
  const expected = [pin.height, pin.hash.slice(2), hexWork(pin)].join(" ");
  if (result.status !== 0 || result.stdout.trim() !== expected) {
    throw new Error("the native header chain refused the checkpoint: " + result.stderr.trim().slice(0, 256));
  }
}

async function walk({ fetch, url, network, height, priorPin, verifiedStart, legacyKeys, log }) {
  const start = verifiedStart ?? {
    hash: network.genesisHash.toLowerCase(), height: 0, totalWork: network.params.startDifficulty, keyBlocks: [],
  };
  if (height < start.height || (priorPin && priorPin.height < start.height)) {
    throw new Error("refusing rollback below the verified checkpoint");
  }
  const headers = [];
  if (priorPin && height < priorPin.height) {
    throw new Error(`refusing rollback: requested pin height ${height} is below prior pin height ${priorPin.height}`);
  }
  let work = BigInt(start.totalWork);
  let previous = null;
  let prevTimestamp = null;
  let genesisTimestamp = network.genesisTimestamp != null ? BigInt(network.genesisTimestamp) : null;
  const keys = new Map(start.keyBlocks);
  let pin = null;
  let sawPrior = priorPin === null;
  const ranges = [];
  for (let from = start.height; from <= height; from += BATCH) {
    ranges.push(Array.from({ length: Math.min(BATCH, height - from + 1) }, (_, i) => from + i));
  }
  for (let r = 0; r < ranges.length; r += IN_FLIGHT) {
    const group = ranges.slice(r, r + IN_FLIGHT);
    const fetched = await Promise.all(group.map((numbers) => headersAt(fetch, url, numbers)));
    for (const [g, numbers] of group.entries()) {
      for (const [i, n] of numbers.entries()) {
        const raw = fetched[g][i];
        if (!raw) throw new Error(`${url} has no block ${n}`);
        const { values, rlp } = readHeader(raw);
        const hash = toHex(keccak256(rlp));
        if (network.coinProofs) headers.push(toHex(rlp).slice(2));
        if (n === start.height && hash !== start.hash && verifiedStart) throw new Error("verified start hash mismatch");
        if (hash !== String(raw.hash).toLowerCase()) throw new Error(`${url}: block ${n} does not hash to the hash the node returned`);
        if (values.number !== BigInt(n)) throw new Error(`${url} returned block ${values.number} for ${n}`);
        if (values.timestamp > MAX_TIMESTAMP) throw new Error(`${url}: block ${n} timestamp out of range`);
        if (n === 0) {
          if (hash !== network.genesisHash.toLowerCase()) throw new Error(`${url}: block 0 is not this build's genesis`);
          if (values.difficulty !== BigInt(network.params.startDifficulty)) {
            throw new Error(`${url}: block 0 does not carry the start difficulty`);
          }
          if (genesisTimestamp !== null && values.timestamp !== genesisTimestamp) {
            throw new Error(`${url}: block 0 timestamp ${values.timestamp} does not match network genesis timestamp ${genesisTimestamp}`);
          }
          genesisTimestamp ??= values.timestamp;
        } else if (n > start.height) {
          if (toHex(values.parentHash) !== previous) {
            throw new Error(`${url}: block ${n} does not follow block ${n - 1}`);
          }
          if (values.timestamp <= prevTimestamp) {
            throw new Error(`${url}: block ${n} timestamp ${values.timestamp} is not after parent timestamp ${prevTimestamp}`);
          }
          const expectedDiff = requiredDifficulty(network.params, genesisTimestamp, n, values.timestamp);
          if (values.difficulty !== expectedDiff) {
            throw new Error(`${url}: block ${n} difficulty ${values.difficulty} does not match ASERT required difficulty ${expectedDiff}`);
          }
        }
        if (values.difficulty === 0n) throw new Error(`${url}: block ${n} carries no difficulty`);
        if (n > start.height) work += values.difficulty;
        if (priorPin && n === priorPin.height) {
          if (hash !== String(priorPin.hash).toLowerCase()) {
            throw new Error(`${url}: block ${n} (${hash}) disagrees with prior pin (${priorPin.hash})`);
          }
          if (priorPin.totalWork != null && work !== BigInt(priorPin.totalWork)) {
            throw new Error(`${url}: block ${n} totalWork ${work} disagrees with prior pin ${priorPin.totalWork}`);
          }
          sawPrior = true;
        }
        if (n % EPOCH_BLOCKS === 0 && n < height) keys.set(n, hash);
        if (n === height) {
          if (raw.totalDifficulty != null && quantity(raw.totalDifficulty) !== work) {
            throw new Error(`${url}: block ${n}'s totalDifficulty is not the sum of the difficulties up to it`);
          }
          const needed = network.coinProofs && !legacyKeys ? checkpointKeys(height) : [...keys.keys()];
          const keyBlocks = needed.map((h) => {
            if (!keys.has(h)) throw new Error("missing checkpoint key block");
            return [h, keys.get(h)];
          });
          pin = { hash, height, totalWork: work.toString(), keyBlocks };
        }
        previous = hash;
        prevTimestamp = values.timestamp;
      }
    }
    log(`walked ${Math.min(height, group.at(-1).at(-1))} of ${height}`);
  }
  if (!sawPrior) {
    throw new Error(`${url}: prior pin at height ${priorPin.height} was not verified on chain`);
  }
  if (network.coinProofs) {
    log("checking proof of work for " + (height - start.height) + " new headers");
    verifySeals(start, headers, pin);
  }
  return { pin, timestamp: prevTimestamp };
}

// Refuse to deploy a checkpoint that clients would reject immediately.
// Leave headroom for the build and distribution of the release. An
// explicit historical --check or --height remains reproducible.
export async function requireFreshPublisher(fetch, endpoints, network, pin, timestamp, now) {
  const { blockTime, futureDrift } = network.params;
  const recent = (t, age) => t <= now + BigInt(futureDrift) && now - t <= BigInt(age);
  if (!recent(timestamp, (CHECKPOINT_WINDOW - 120) * blockTime)) throw new Error("stale publisher checkpoint");
  await Promise.all(endpoints.map(async (url) => {
    const raw = await call(fetch, url, "eth_getBlockByNumber", ["latest", false]);
    const { values, rlp } = readHeader(raw);
    const distance = values.number - BigInt(pin.height);
    if (distance <= 0n || distance > BigInt(CHECKPOINT_WINDOW - 120) ||
        !recent(values.timestamp, MAX_TIP_AGE) || values.timestamp <= timestamp ||
        toHex(keccak256(rlp)) !== String(raw.hash).toLowerCase()) {
      throw new Error("publisher source has no recent tip above the checkpoint");
    }
  }));
}

// Whether `url` holds `pin`'s header and key blocks. True when it agrees,
// false when it does not hold the pin's height yet; throws when it differs.
async function agrees({ fetch, url, pin }) {
  const numbers = [pin.height, ...pin.keyBlocks.map(([h]) => h)];
  const raws = await headersAt(fetch, url, numbers);
  if (!raws[0]) return false;
  const want = [pin.hash, ...pin.keyBlocks.map(([, hash]) => hash)];
  for (const [i, raw] of raws.entries()) {
    const hash = raw ? toHex(keccak256(readHeader(raw).rlp)) : null;
    if (hash !== want[i] || String(raw.hash).toLowerCase() !== hash) {
      throw new Error(`${url} disagrees: its block ${numbers[i]} is not ${want[i]}`);
    }
  }
  return true;
}

// The pin of the network the endpoints serve. `endpoints` are tried in
// order for the walk; every other one that answers must agree, and at least
// `minAgreed` endpoints (default 2 whenever 2+ endpoints are configured) must
// confirm the pin or the call fails closed.
export async function makePin({
  endpoints = PUBLIC_ENDPOINTS,
  networks = NETWORKS,
  depth = DEFAULT_DEPTH,
  height = null,
  minAgreed = endpoints.length >= 2 ? 2 : 1,
  priorPin = null,
  verifiedStart = null,
  // Preserve verification of historic releases carrying every epoch key.
  legacyKeys = false,
  fetch = globalThis.fetch,
  log = () => {},
} = {}) {
  if (endpoints.length === 0) throw new Error("no endpoint to take the pin from");
  if (!Number.isInteger(minAgreed) || minAgreed < 1) throw new Error(`invalid minAgreed: ${minAgreed}`);
  if (endpoints.length < minAgreed) {
    throw new Error(`quorum requires at least ${minAgreed} endpoints, got ${endpoints.length}`);
  }
  const failures = [];
  for (const [i, url] of endpoints.entries()) {
    let chainId;
    let network;
    let at;
    try {
      chainId = quantity(await call(fetch, url, "eth_chainId"));
      network = networkOf(networks, chainId);
      if (!network) throw new Error(`${url} serves network ${chainId}, which this build does not know`);
      const tip = Number(quantity(await call(fetch, url, "eth_blockNumber")));
      if (!Number.isSafeInteger(tip) || tip < 0) throw new Error("invalid reported height");
      at = height ?? tip - depth;
      if (!Number.isSafeInteger(at) || at < 1 || at > tip) throw new Error(`${url}'s tip is block ${tip}: no pin at block ${at}`);
    } catch (err) {
      failures.push(err.message);
      log(`skipping ${url}: ${err.message}`);
      continue;
    }
    const effectivePrior = priorPin ?? network.pin ?? null;
    if (network.coinProofs && (minAgreed < 2 || new Set(endpoints.map((e) => new URL(e).origin)).size !== endpoints.length)) {
      throw new Error("public checkpoints require at least two distinct sources");
    }
    let start = null;
    if (verifiedStart) {
      const id = String(chainId);
      if (!network.coinProofs || String(verifiedStart.chainId) !== id || legacyKeys) throw new Error("wrong checkpoint network or format");
      const base = { [id]: { ...network, pin: null } };
      start = withServedPin(base, verifiedStart)[id].pin;
      if (!start || start.keyBlocks.length > 3 || BigInt(start.totalWork) > U256_MAX) throw new Error("invalid verified start");
      if (at - start.height > 8192) throw new Error("checkpoint too far behind; verify a fresh start offline");
    }
    log("walking " + url + " from " + (start?.height ?? 0) + " to block " + at);
    const { pin, timestamp } = await walk({ fetch, url, network, height: at, priorPin: effectivePrior, verifiedStart: start, legacyKeys, log });
    let agreed = 1;
    for (const other of endpoints.filter((_, j) => j !== i)) {
      let otherChain;
      try {
        otherChain = quantity(await call(fetch, other, "eth_chainId"));
      } catch (err) {
        log(`not checked against ${other}: ${err.message}`);
        continue;
      }
      if (otherChain !== chainId) throw new Error(`${other} serves network ${otherChain}, not ${chainId}`);
      if (await agrees({ fetch, url: other, pin })) agreed += 1;
      else log(`not checked against ${other}: it does not hold block ${at} yet`);
    }
    if (agreed < minAgreed) {
      throw new Error(
        `quorum not met for pin at block ${at}: only ${agreed} of ${endpoints.length} endpoints agreed (need at least ${minAgreed})`,
      );
    }
    if (network.coinProofs && height === null) {
      await requireFreshPublisher(fetch, endpoints, network, pin, timestamp, BigInt(Math.floor(Date.now() / 1000)));
    }
    log(`pin at block ${at}: ${pin.hash}, agreed by ${agreed} of ${endpoints.length} endpoints`);
    return { chainId: chainId.toString(), ...pin };
  }
  throw new Error(`no endpoint gave a pin: ${failures.join("; ")}`);
}

// Fails unless the endpoints give `pin` (of network `chainId`) at its height.
export async function checkPin({ pin, chainId, ...options }) {
  const made = await makePin({ ...options, height: pin.height, legacyKeys: pin.keyBlocks.length > 3 });
  if (made.chainId !== String(chainId)) throw new Error(`the endpoints serve network ${made.chainId}, not ${chainId}`);
  const want = JSON.stringify({ hash: pin.hash.toLowerCase(), height: pin.height, totalWork: String(pin.totalWork), keyBlocks: pin.keyBlocks.map(([h, hash]) => [h, hash.toLowerCase()]) });
  const got = JSON.stringify({ hash: made.hash, height: made.height, totalWork: made.totalWork, keyBlocks: made.keyBlocks });
  if (want !== got) throw new Error(`the pin differs from the nodes' headers:\n  pin:   ${want}\n  nodes: ${got}`);
  return made;
}

// A reviewed emergency bootstrap may be newer than a retained workflow
// artifact. Never let an older artifact hide it or a tie decide a fork.
export function publisherStart(bootstrap, candidate) {
  const id = "6777972";
  const read = (p) => {
    if (p?.chainId !== id) throw new Error("wrong checkpoint network");
    const pin = withServedPin(NETWORKS, p)[id].pin;
    if (!pin || pin.keyBlocks.length > 3 || BigInt(pin.totalWork) > U256_MAX) {
      throw new Error("invalid publisher checkpoint");
    }
    return { chainId: id, ...pin };
  };
  const a = read(bootstrap);
  const b = read(candidate);
  if (a.height === b.height && JSON.stringify(a) !== JSON.stringify(b)) {
    throw new Error("conflicting publisher checkpoints at the same height");
  }
  return a.height > b.height ? a : b;
}

async function main(argv) {
  const endpoints = [];
  let depth = null;
  let height = null;
  let out = null;
  let check = null;
  let prior = null;
  let verified = null;
  let allowSingle = false;
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    const value = () => {
      if (i + 1 >= argv.length) throw new Error(`${arg} needs a value`);
      return argv[++i];
    };
    if (arg === "--endpoint") endpoints.push(value());
    else if (arg === "--depth") depth = Number(value());
    else if (arg === "--height") height = Number(value());
    else if (arg === "--out") out = value();
    else if (arg === "--prior") prior = value();
    else if (arg === "--verified-start") verified = value();
    else if (arg === "--allow-single") allowSingle = true;
    else if (arg === "--check") check = argv[i + 1] && !argv[i + 1].startsWith("--") ? argv[++i] : "";
    else throw new Error(`unknown argument ${arg}`);
  }
  if (depth !== null && height !== null) throw new Error("choose either --depth or --height");
  depth ??= DEFAULT_DEPTH;
  const log = (line) => process.stderr.write(`${line}\n`);
  const list = endpoints.length > 0 ? endpoints : PUBLIC_ENDPOINTS;
  const minAgreed = allowSingle ? 1 : 2;
  const priorPin = prior ? JSON.parse(await readFile(prior, "utf8")) : null;
  const verifiedStart = verified ? publisherStart(
    JSON.parse(await readFile(new URL("./verified-start.json", import.meta.url), "utf8")),
    JSON.parse(await readFile(verified, "utf8")),
  ) : null;
  const options = { endpoints: list, minAgreed, priorPin, verifiedStart, log };
  if (check !== null) {
    let pin;
    let chainId = "6777972";
    if (check) {
      ({ chainId, ...pin } = JSON.parse(await readFile(check, "utf8")));
    } else {
      pin = NETWORKS[chainId].pin;
    }
    await checkPin({ pin, chainId, ...options });
    log("the pin matches the nodes' headers");
    return;
  }
  if (!Number.isSafeInteger(depth) || depth < 0) throw new Error("invalid depth");
  const pin = await makePin({ ...options, depth, height });
  const text = `${JSON.stringify(pin)}\n`;
  if (out) await writeFile(out, text);
  else process.stdout.write(text);
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  main(process.argv.slice(2)).catch((err) => {
    process.stderr.write(`make-pin: ${err.message}\n`);
    process.exit(1);
  });
}

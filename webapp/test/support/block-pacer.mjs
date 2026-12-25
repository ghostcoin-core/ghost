// Seals a test node's blocks at a bounded pace, through the node's own
// miner_start / miner_stop RPC: each cycle starts the miner with 1 thread,
// polls eth_blockNumber every 5 ms until the head is above what it was before
// the start (at most 30 s), keeps it running while txpool_status reports
// pending transactions (at most 5 s or 20 blocks in the cycle), stops the
// miner, waits until eth_mining is false, then sleeps `intervalMs`. The node's
// miner seals an empty block first on every start, and on the test network
// that one wins the race against the block that would include a transaction
// slow to verify; mining on gives that block its chance. Left mining, the internal network's node seals a
// block about every 20 ms, far more headers than the page can check in its
// worker; paced, its chain grows by about one block (a few at most) per cycle.
//
// Before the paced cycles comes a warm-up: the miner runs unpaced until the
// latest block's baseFeePerGas (eth_getBlockByNumber) equals its parent's.
// The internal network starts at a base fee of 1 gwei and each empty block
// lowers it by an eighth, so for about 140 blocks the fee changes on every
// block; paced, that would be minutes in which every proof sees a new fee.
// The warm-up ends after at most `warmUpBlocks` blocks or `warmUpMs`, settled
// or not, and the pacer goes on pacing. The `warmUpMs` deadline holds while a
// call is awaited too: an RPC call still unanswered at the deadline ends the
// warm-up there, unsettled, and the miner is stopped (allowing that stop up to
// 5 s) before the paced cycles begin.
//
// `rpc(method, params)` is the test's JSON-RPC call. `warmUp` resolves once
// the warm-up is over, to `{ settled, blocks, ms, baseFee }` (`baseFee` is
// the latest block's, a bigint, or null if none was read). `stop()` ends the
// loop and resolves once the miner is stopped.
//
// Importing this file runs nothing.

import { EXPIRED, until } from "./deadline.mjs";

const POLL_MS = 5;
const SEAL_LIMIT_MS = 30_000;
const WARM_UP_POLL_MS = 20;
const PENDING_LIMIT_MS = 5_000;
const PENDING_LIMIT_BLOCKS = 20;
const WARM_UP_STOP_MS = 5_000;

const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

export function startBlockPacer({ rpc, intervalMs = 2000, warmUpBlocks = 1000, warmUpMs = 120_000 }) {
  let running = true;
  let wake = null;
  // A sleep that stop() cuts short.
  const pause = (ms) =>
    new Promise((resolve) => {
      const timer = setTimeout(done, ms);
      function done() {
        clearTimeout(timer);
        wake = null;
        resolve();
      }
      wake = done;
    });
  const call = (deadline, method, params) => until(deadline, () => rpc(method, params));
  const head = async (deadline) => BigInt(await call(deadline, "eth_blockNumber"));
  let stopError = null;
  let pendingStarts = 0;
  let cycleStarted = null;

  async function minerStart(deadline) {
    // The deadline ends the wait, but cannot cancel the underlying RPC.
    let waiting = true;
    async function start() {
      pendingStarts += 1;
      try {
        await rpc("miner_start", [1]);
        // Any successful start lets the active cycle begin polling for a seal.
        if (!waiting) cycleStarted?.resolve();
      } finally {
        if (!waiting && !cycleStarted) {
          await minerStop().catch((err) => console.error(`block pacer: late stop: ${err.message}`));
        }
        pendingStarts -= 1;
      }
    }
    try {
      await until(deadline, () => cycleStarted ? Promise.race([start(), cycleStarted.promise]) : start());
    } finally {
      waiting = false;
    }
  }

  async function untilSealed(before) {
    const deadline = Date.now() + SEAL_LIMIT_MS;
    while (running && Date.now() < deadline) {
      if ((await head(deadline)) > before) return;
      await sleep(POLL_MS);
    }
  }

  async function minerStop(limit = SEAL_LIMIT_MS) {
    const deadline = Date.now() + limit;
    try {
      await call(deadline, "miner_stop");
      while ((await call(deadline, "eth_mining")) !== false) {
        await sleep(Math.min(POLL_MS, deadline - Date.now()));
      }
      stopError = null;
    } catch (err) {
      stopError = err === EXPIRED ? new Error("timed out confirming miner shutdown") : err;
      throw stopError;
    }
  }

  // Keeps the miner running while the pool has pending transactions, up to
  // PENDING_LIMIT_MS from now or PENDING_LIMIT_BLOCKS above `before`.
  async function whilePending(before) {
    const deadline = Date.now() + PENDING_LIMIT_MS;
    while (running && Date.now() < deadline) {
      if ((await head(deadline)) - before >= BigInt(PENDING_LIMIT_BLOCKS)) return;
      if (!running) return;
      const pool = await call(deadline, "txpool_status");
      if (BigInt(pool.pending ?? 0) === 0n) return;
      await sleep(POLL_MS);
    }
  }

  async function cycle() {
    const before = await head(Date.now() + SEAL_LIMIT_MS);
    if (!running) return;
    cycleStarted = Promise.withResolvers();
    try {
      await minerStart(Date.now() + SEAL_LIMIT_MS);
      await untilSealed(before);
      await whilePending(before);
    } catch (err) {
      if (err !== EXPIRED) throw err;
    } finally {
      cycleStarted = null;
      await minerStop();
    }
  }

  // The latest block's number and base fee, and whether that fee equals its
  // parent's, read through `call`.
  async function baseFee(call) {
    const latest = await call("eth_getBlockByNumber", ["latest", false]);
    const number = BigInt(latest.number);
    const fee = latest.baseFeePerGas == null ? null : BigInt(latest.baseFeePerGas);
    if (number === 0n || fee === null) return { number, fee, settled: false };
    const parent = await call("eth_getBlockByNumber", [`0x${(number - 1n).toString(16)}`, false]);
    const parentFee = parent.baseFeePerGas == null ? null : BigInt(parent.baseFeePerGas);
    return { number, fee, settled: fee === parentFee };
  }

  async function warmUp() {
    const began = Date.now();
    const deadline = began + warmUpMs;
    let first = null;
    let seen = { number: null, fee: null, settled: false };
    let mining = false;
    let expired = false;
    try {
      while (running) {
        seen = await baseFee((method, params) => call(deadline, method, params));
        first ??= seen.number;
        if (!running || seen.settled) break;
        if (seen.number - first >= BigInt(warmUpBlocks) || Date.now() >= deadline) break;
        if (!mining) {
          mining = true;
          await minerStart(deadline);
        }
        await sleep(Math.min(WARM_UP_POLL_MS, deadline - Date.now()));
      }
    } catch (err) {
      if (err !== EXPIRED) throw err;
      expired = true;
    } finally {
      // After a stalled call the miner may be running whatever `mining` says;
      // the paced cycles stop it again if this stop stalls too.
      if (mining || expired) await minerStop(WARM_UP_STOP_MS);
    }
    return {
      settled: expired ? false : seen.settled,
      blocks: first === null ? 0 : Number(seen.number - first),
      ms: Date.now() - began,
      baseFee: seen.fee,
    };
  }

  const warmedUp = warmUp().catch((err) => {
    // Pacing goes on; the result says the fee was not seen to settle.
    if (running) console.error(`block pacer: warm-up: ${err.message}`);
    return { settled: false, blocks: 0, ms: 0, baseFee: null, error: err.message };
  });

  const loop = (async () => {
    await warmedUp;
    while (running) {
      try {
        await cycle();
      } catch (err) {
        // The node's failures show in the test itself; the next cycle tries
        // again.
        if (running && err !== EXPIRED) console.error(`block pacer: ${err.message}`);
      }
      if (running) await pause(intervalMs);
    }
  })();

  return {
    warmUp: warmedUp,
    async stop() {
      running = false;
      wake?.();
      await loop;
      if (pendingStarts) throw new Error("cannot confirm miner shutdown: miner_start still pending");
      if (stopError) throw stopError;
    },
  };
}

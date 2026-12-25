// Vanish, a partial Summon and a Claim with the real prover against a real
// release `geth` of ghost-node, not the stand-in: a one-node internal
// network (chain 6777971) that mines its own blocks. The web app's flow
// controller drives it exactly as the page does, with a connected wallet:
// the commit is an account transaction (type 0x52) the tests' wallet
// connector (support/env.mjs, standing in for the Ghost Snap) signs with the
// ML-DSA-44 key of the tests' seed, which the flow sends with
// eth_sendRawTransaction. That account is the miner's etherbase, so block
// rewards fund it; no elliptic-curve key or keystore is used. The Phantom
// Keys are 24 words and the save checks are answered with words. The test
// then reads the chain itself: the commit transaction's type and sender, its
// 446 bytes of version 0x0003 with the coin's salt, its 380-byte note and
// the key's 16-byte lookup tag (decision 0004), its
// leaf, the salt and the note the node serves back beside it, the reveal's
// marker, the version 2 reveal log (spec 10, section 4) with the remainder's
// leaf and its whole 380-byte note, the same note read back from the tree,
// the recipient's balance, and the claim.
//
// GHOST_NODE_GETH is the path to the geth binary (webapp/scripts/build-node.sh
// builds one at the commit in NODE_COMMIT). Without it the test prints
// `SKIP: GHOST_NODE_GETH is not set` and runs nothing. It is not loaded from
// test/index.js.
//
// The genesis is the internal network's (params/ghost InternalNetGenesis in
// ghost-node, written out in its scripts/internal-net.sh, which a test in
// ghost-node keeps equal to it).

import assert from "node:assert/strict";
import { spawn, spawnSync } from "node:child_process";
import { randomBytes } from "node:crypto";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";

import { concat, fromHex, toHex, toQuantity } from "../../src/bytes.mjs";
import { DEFAULT_COMMIT_ENTRY, createFlow } from "../../src/flow.mjs";
import { HEADER_FIELDS, readHeader } from "../../src/header.mjs";
import { cleanUp } from "../support/cleanup.mjs";
import { startBlockPacer } from "../support/block-pacer.mjs";
import { TEST_WALLET_ADDRESS, loadModule, nodeProver, testConnector } from "../support/env.mjs";

const GETH = process.env.GHOST_NODE_GETH;
const NETWORK_ID = 6_777_971n;
const GHOST = 10n ** 18n;
const SALT_BYTES = 16;
const PAGE = 4096;
// A reveal proves against the root of the block this many below the tip.
const SETTLE_DEPTH = 2;
// The internal network's chain constants (spec 06, section 4.2, with its
// genesis difficulty as D_START = D_MIN = 1).
const INTERNAL_CHAIN_PARAMS = { blockTime: 30, halfLife: 3600, startDifficulty: 1, minDifficulty: 1, futureDrift: 30 };

const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

// The save check's answers: the key's words at `positions`.
function answersFor(key, positions) {
  const words = key.split(" ");
  return positions.map((p) => words[p - 1]);
}

function rpcClient(url) {
  let id = 0;
  return async function call(method, params = [], signal) {
    id += 1;
    const response = await fetch(url, {
      signal,
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id, method, params }),
    });
    const body = await response.json();
    if (body.error) throw new Error(`${method}: ${body.error.message}`);
    return body.result;
  };
}

// A one-node internal network in a temporary directory: init, then geth
// with the tests' wallet account as its etherbase and HTTP JSON-RPC (miner
// API included) on a port the system picks. It mines only while the block
// pacer has started its miner.
async function startGeth() {
  const dir = await mkdtemp(join(tmpdir(), "ghost-real-node-"));
  try {
    return await launchGeth(dir);
  } catch (err) {
    await rm(dir, { recursive: true, force: true });
    throw err;
  }
}

async function launchGeth(dir) {
  const run = (args) => {
    const result = spawnSync(GETH, args, { encoding: "utf8" });
    if (result.status !== 0) throw new Error(`geth ${args.join(" ")} failed:\n${result.stderr}`);
  };
  const genesis = join(dir, "genesis.json");
  await writeFile(genesis, await readFile(new URL("./internal-genesis.json", import.meta.url)));
  const datadir = join(dir, "node");
  run(["--datadir", datadir, "init", genesis]);
  const miner = TEST_WALLET_ADDRESS;

  const child = spawn(
    GETH,
    [
      "--datadir", datadir,
      "--networkid", String(NETWORK_ID),
      "--syncmode", "full",
      "--port", "0",
      "--authrpc.port", "0",
      "--nat", "none",
      "--nodiscover",
      "--ipcdisable",
      "--http", "--http.addr", "127.0.0.1", "--http.port", "0",
      // txpool: the block pacer keeps mining while a transaction is pending.
      "--http.api", "eth,net,web3,ghost,miner,txpool",
      // Not mining from the start: the block pacer starts and stops the
      // miner through the node's own RPC.
      "--miner.threads", "1", "--miner.etherbase", miner,
      // No empty pre-seal block: a pending reveal lands in the next sealed
      // block instead of racing an empty one sealed while it is verified.
      "--miner.noempty",
      "--verbosity", "3",
    ],
    { stdio: ["ignore", "pipe", "pipe"] },
  );
  let output = "";
  let exited = null;
  child.on("exit", (code, signal) => {
    exited = signal || String(code);
  });
  let started = false;
  const url = await new Promise((resolve, reject) => {
    const timer = setTimeout(() => reject(new Error(`geth opened no HTTP endpoint:\n${output.slice(-4000)}`)), 120_000);
    const onData = (chunk) => {
      output = (output + chunk).slice(-200_000);
      if (started) return;
      // The JSON-RPC server, not the engine API's (which has auth=true).
      const http = /HTTP server started.*endpoint=([0-9.]+:\d+).*auth=false/.exec(output);
      if (http) {
        started = true;
        clearTimeout(timer);
        resolve(`http://${http[1]}/`);
      }
    };
    child.on("error", (err) => {
      clearTimeout(timer);
      reject(err);
    });
    child.stdout.on("data", onData);
    child.stderr.on("data", onData);
    child.on("exit", () => {
      clearTimeout(timer);
      reject(new Error(`geth stopped (${exited}):\n${output.slice(-4000)}`));
    });
  }).catch((err) => {
    child.kill("SIGKILL");
    throw err;
  });
  return {
    url,
    miner,
    rpc: rpcClient(url),
    alive: () => exited === null,
    tail: () => output.slice(-6000),
    async stop() {
      if (exited === null) {
        child.kill("SIGTERM");
        for (let i = 0; i < 100 && exited === null; i += 1) await sleep(100);
        if (exited === null) child.kill("SIGKILL");
      }
      await rm(dir, { recursive: true, force: true });
    },
  };
}

if (!GETH) {
  console.log("SKIP: GHOST_NODE_GETH is not set");
} else {
  test("Vanish, a partial Summon and a Claim against a real ghost-node", { timeout: 3_600_000 }, async (t) => {
    const ghost = await loadModule();
    const node = await startGeth();
    const cleanup = [() => node.stop()];
    t.after(() => cleanUp(cleanup.reverse()));
    // Left mining, the node seals a block about every 20 ms, tens of
    // thousands of headers over the test, each of which the page checks in
    // its worker (seal and difficulty) from genesis on. Paced, the chain
    // grows by about one block every 2 seconds. First the pacer lets the
    // node mine unpaced until its base fee settles at the floor (about 140
    // blocks from the genesis's 1 gwei), so that a proof does not see a new
    // fee on every paced block.
    const pacer = startBlockPacer({ rpc: node.rpc, intervalMs: 2000 });
    cleanup.push(() => pacer.stop());
    const warm = await pacer.warmUp;
    if (warm.settled) {
      console.log(`block pacer: base fee settled at ${warm.baseFee} wei after ${warm.blocks} blocks (${warm.ms} ms)`);
    } else {
      console.log(
        `block pacer: base fee not settled after ${warm.blocks} blocks (${warm.ms} ms); ` +
          `latest base fee ${warm.baseFee ?? "unknown"} wei${warm.error ? ` (${warm.error})` : ""}; pacing anyway`,
      );
    }
    const { rpc } = node;
    const prover = nodeProver();
    cleanup.push(() => prover.terminate());

    const blockNumber = async () => Number(BigInt(await rpc("eth_blockNumber")));
    const balance = async (address) => BigInt(await rpc("eth_getBalance", [address, "latest"]));

    async function waitFor(what, check, { ms = 1000, limit = 1800 } = {}) {
      for (let i = 0; i < limit; i += 1) {
        assert.ok(node.alive(), `geth stopped while waiting for ${what}`);
        const value = await check();
        if (value) return value;
        await sleep(ms);
      }
      throw new Error(`timed out waiting for ${what}`);
    }

    // The node's state as it bears on a transaction it was expected to take
    // into a block: its pool, whether it mines, its head, the transaction
    // and its receipt, the sender's nonces, and the last lines of its log.
    // Each answer is bounded, so a node that no longer answers still leaves
    // a dump.
    async function chainState(hash, sender = node.miner) {
      const ask = async (method, params = []) => {
        let timer;
        const late = new Promise((_, reject) => {
          timer = setTimeout(() => reject(new Error("no answer in 5 s")), 5000);
        });
        try {
          return JSON.stringify(await Promise.race([rpc(method, params), late]));
        } catch (err) {
          return `error: ${err.message}`;
        } finally {
          clearTimeout(timer);
        }
      };
      const content = await ask("txpool_content");
      const lines = [
        `txpool_status: ${await ask("txpool_status")}`,
        `txpool_content: ${content.length > 4000 ? `${content.slice(0, 4000)}... (${content.length} chars)` : content}`,
        `eth_mining: ${await ask("eth_mining")}`,
        `head block: ${await ask("eth_blockNumber")}`,
      ];
      if (hash) {
        lines.push(
          `eth_getTransactionByHash ${hash}: ${await ask("eth_getTransactionByHash", [hash])}`,
          `eth_getTransactionReceipt ${hash}: ${await ask("eth_getTransactionReceipt", [hash])}`,
        );
      }
      lines.push(
        `nonce of ${sender}: latest ${await ask("eth_getTransactionCount", [sender, "latest"])}, ` +
          `pending ${await ask("eth_getTransactionCount", [sender, "pending"])}`,
        `--- last lines of geth's log ---\n${node.tail()}`,
      );
      return lines.join("\n");
    }

    // A wait on the chain itself (a receipt, a block depth): the pacer seals
    // a block about every 2 seconds, so a minute without it means the node
    // is stuck, and the test fails with the node's state instead of waiting
    // out the job's time limit. A check whose RPC call hangs counts too.
    const CHAIN_WAIT_MS = 60_000;
    async function waitOnChain(what, check, hash) {
      let timer;
      const late = new Promise((_, reject) => {
        timer = setTimeout(() => reject(new Error(`timed out waiting for ${what}`)), CHAIN_WAIT_MS);
      });
      try {
        return await Promise.race([waitFor(what, check, { limit: CHAIN_WAIT_MS / 1000 }), late]);
      } catch (err) {
        if (!node.alive()) throw err;
        throw new Error(`${err.message} (within ${CHAIN_WAIT_MS / 1000} s)\n--- node state ---\n${await chainState(hash)}`);
      } finally {
        clearTimeout(timer);
      }
    }

    // Every leaf of coin tree 0 with the salt served beside it (null when
    // there is none), and every spent coin marker, as of the tip.
    async function chainTree() {
      const tip = await rpc("eth_getBlockByNumber", ["latest", false]);
      // The node's shape: the page roots as an array, and a page as
      // `{ kind, treeIndex, page, filled, entries: [{ leaf, note, salt? }] }`.
      const pageRoots = await rpc("ghost_getPageRoots", ["coin", "0x0", tip.hash]);
      assert.ok(Array.isArray(pageRoots), "the page roots are an array");
      const leaves = [];
      const notes = [];
      const salts = [];
      for (let p = 0; p < pageRoots.length; p += 1) {
        const page = await rpc("ghost_getTreePage", ["coin", "0x0", toQuantity(p), tip.hash]);
        assert.equal(page.entries.length, Number(BigInt(page.filled)), `page ${p} holds \`filled\` entries`);
        leaves.push(...page.entries.map((entry) => String(entry.leaf).toLowerCase()));
        notes.push(...page.entries.map((entry) => String(entry.note).toLowerCase()));
        salts.push(...page.entries.map((entry) => (entry.salt === undefined ? null : String(entry.salt).toLowerCase())));
      }
      const markers = [];
      for (let p = 0; ; p += 1) {
        const page = await rpc("ghost_getTreePage", ["coin-markers", "0x0", toQuantity(p), tip.hash]);
        markers.push(...page.markers.map((m) => String(m).toLowerCase()));
        if (Number(BigInt(page.count)) < PAGE) break;
      }
      return { leaves, notes, salts, markers };
    }

    // Until `block` is 2 blocks deep, so that the settled tree holds the
    // coin the transaction `hash` in it added.
    async function waitSettledAfter(block, hash) {
      await waitOnChain(`block ${block + SETTLE_DEPTH}`, async () => (await blockNumber()) >= block + SETTLE_DEPTH, hash);
    }

    // Each stage the flow reports is logged once, so a resend of a reveal the
    // node refused while its head kept moving shows in the job's log.
    let lastStage = null;
    // The Sent state of the commit, the reveal and the claim (the last one,
    // should a reveal be proved again), as the page shows it: the
    // transaction hash and amount, before its block.
    const sentSeen = { vanish: null, reveal: null, claim: null };
    const onChange = (state) => {
      const stage = state.progress?.stage ?? null;
      if (stage !== null && stage !== lastStage) console.log(`flow: ${stage}`);
      lastStage = stage;
      const v = state.vanish;
      const r = state.summon?.lastReveal;
      const c = state.summon?.claim;
      if (v?.stage === "sent" && !sentSeen.vanish) sentSeen.vanish = { txHash: v.txHash, amount: v.amount };
      if (r?.stage === "sent" && sentSeen.reveal?.txHash !== r.txHash) sentSeen.reveal = { txHash: r.txHash, out: r.out };
      if (c?.stage === "sent" && sentSeen.claim?.txHash !== c.txHash) sentSeen.claim = { txHash: c.txHash, amount: c.amount };
    };
    // The pacer has the node seal a block about every 2 seconds throughout,
    // so its tip never holds still: a reveal it refuses while its head kept
    // moving is sent again after a short wait, or proved again against the
    // settled root of the tip by then, and that gets the Summon and the
    // Claim through.
    //
    // This build pins no network, so the test adds the internal network's
    // entry, starting the page's header chain at the genesis of the node it
    // started itself; every header after it is checked in the worker, seal
    // and difficulty included, at the internal network's test constants.
    const genesisBlock = await rpc("eth_getBlockByNumber", ["0x0", false]);
    const networks = {
      [String(NETWORK_ID)]: {
        params: INTERNAL_CHAIN_PARAMS,
        genesisTimestamp: Number(BigInt(genesisBlock.timestamp)),
        genesisHash: genesisBlock.hash,
        pin: null,
      },
    };
    // Each block's timestamp must exceed its parent's, so a node sealing
    // faster than a block a second dates its chain ahead of real time; paced,
    // it no longer does, and the clock stays as a guard. The page's clock
    // here is the later of the wall clock and the latest block's timestamp
    // of the node the test started, read every 250 ms, so the 30-second
    // drift rule holds against the node's own time; it never runs behind
    // real time.
    let nodeTime = Number(BigInt((await rpc("eth_getBlockByNumber", ["latest", false])).timestamp));
    const controller = new AbortController();
    const followNodeTime = (async () => {
      while (!controller.signal.aborted && node.alive()) {
        try {
          const latest = await rpc("eth_getBlockByNumber", ["latest", false], controller.signal);
          nodeTime = Math.max(nodeTime, Number(BigInt(latest.timestamp)));
        } catch {
          // The next read tries again; the node's failures show elsewhere.
        }
        if (!controller.signal.aborted) await sleep(250);
      }
    })();
    cleanup.push(() => {
      controller.abort();
      return followNodeTime;
    });
    const clock = () => Math.max(Math.floor(Date.now() / 1000), nodeTime);
    const flow = createFlow({ prover, endpoint: node.url, networks, pollMs: 1000, maxPolls: 1800, onChange, clock });

    try {
      assert.equal(BigInt(await rpc("eth_chainId")), NETWORK_ID);
      assert.equal((await rpc("eth_getBlockByNumber", ["0x0", false])).timestamp, "0x6abda280", "the internal network's genesis");
      // Test funds come only from block rewards, to the wallet's account.
      await waitFor("the wallet's funds", async () => (await balance(node.miner)) >= 2n * GHOST);

      // The node's headers are the 23 items of decision 0004: the page
      // re-encodes one from the node's JSON and gets the node's own hash, and
      // refuses the header without its lookup fields.
      const latestHeader = await rpc("eth_getBlockByNumber", ["latest", false]);
      const { values, rlp } = readHeader(latestHeader);
      assert.equal(HEADER_FIELDS.length, 23);
      assert.equal(toHex(ghost.keccak256(rlp)), latestHeader.hash, "the page's header hash is the node's");
      for (const name of ["coinLookupRoot", "dataLookupRoot", "coinMarkerRoot", "lookupDigest"]) {
        assert.equal(values[name].length, 32, `the node serves ${name}`);
      }
      const { [HEADER_FIELDS[22][0]]: _digest, ...withoutDigest } = latestHeader;
      assert.throws(() => readHeader(withoutDigest), /the header has no lookupDigest/);

      // --- The wallet: connected, as the page connects the Ghost Snap ---
      assert.equal(await flow.walletConnect(testConnector()), TEST_WALLET_ADDRESS);
      assert.ok(flow.state.wallet.balance >= 2n * GHOST, "the wallet shows the account's balance");

      // --- Vanish: 1 GHOST into a new key of 24 words, its save check
      // answered with three of its words ---
      const key = await flow.vanishStart("1");
      assert.match(key, /^[a-z]+( [a-z]+){23}$/, "a new key of 24 words");
      const positions = flow.vanishSaved();
      const sent = await flow.vanishCheck(answersFor(key, positions));
      assert.equal(sent.ok, true);
      assert.equal(flow.state.vanish.stage, "done");

      // On chain: a transaction to the commit entry address of 1 GHOST whose
      // data is the 446 bytes of a salted commit (ghostpriv
      // SaltedCommitDataSize), version 0x0003, F, the salt, the 380-byte
      // note and the key's lookup tag, and a new leaf C = K(tag, COIN_V2, F, v).
      const commitTx = await rpc("eth_getTransactionByHash", [sent.txHash]);
      assert.equal(commitTx.type, "0x52", "a quantum-safe account transaction");
      // The sender is derived from the key: the wallet's nonce moved.
      assert.equal(BigInt(await rpc("eth_getTransactionCount", [TEST_WALLET_ADDRESS, "latest"])), 1n);
      assert.equal(String(commitTx.to).toLowerCase(), DEFAULT_COMMIT_ENTRY);
      assert.equal(BigInt(commitTx.value), GHOST);
      const data = fromHex(commitTx.input);
      assert.equal(data.length, 446);
      assert.equal(toHex(data.slice(0, 2)), "0x0003");
      const salt = data.slice(34, 34 + SALT_BYTES);
      const note = data.slice(34 + SALT_BYTES, 34 + SALT_BYTES + 380);
      assert.equal(note.length, 380, "note version 3");
      const lookupTag = data.slice(34 + SALT_BYTES + 380);
      assert.equal(lookupTag.length, 16, "the 16-byte lookup tag after the note");
      assert.ok(lookupTag.some((b) => b !== 0), "a lookup tag the node takes: never zero");
      const commitReceipt = await rpc("eth_getTransactionReceipt", [sent.txHash]);
      assert.equal(commitReceipt.status, "0x1");
      // Sent as soon as the wallet had it, Done in the block that holds it.
      assert.deepEqual(sentSeen.vanish, { txHash: sent.txHash, amount: GHOST });
      assert.equal(flow.state.vanish.block, Number(BigInt(commitReceipt.blockNumber)), "Done at the commit's own block");
      const coin = toHex(ghost.coinCommitment(data.slice(2, 34), GHOST, 2));
      let tree = await chainTree();
      const coinAt = tree.leaves.indexOf(coin);
      assert.ok(coinAt >= 0, "the commit's leaf is in the coin tree");
      // The node serves the coin's salt back beside its leaf.
      assert.equal(tree.salts[coinAt], toHex(salt), "the salt is read back with the leaf");
      assert.equal(tree.notes[coinAt], toHex(note), "the 380-byte note is read back with the leaf");
      // The note on chain opens with the key, the salt read back beside it.
      const restored = ghost.restore({
        chainId: NETWORK_ID,
        key,
        records: concat([fromHex(coin, 32), note]),
        salts: [fromHex(tree.salts[coinAt], SALT_BYTES)],
        markers: new Uint8Array(0),
      });
      assert.equal(restored.length, 1);
      assert.equal(restored[0].amount, GHOST);
      assert.equal(toHex(restored[0].salt), toHex(salt));
      // The coin's marker, from the key and the coin's salt.
      const marker = toHex(restored[0].marker);
      assert.ok(!tree.markers.includes(marker));

      // --- Summon: 0.25 GHOST to a fresh address, from the same wallet
      // and nobody else committing. The coin's own block counts once it is
      // 2 deep; until then the page shows one plain line and the Summon
      // goes on by itself, with no extra step ---
      const commitBlock = Number(BigInt(commitReceipt.blockNumber));
      const recipient = toHex(randomBytes(20));
      assert.equal(await balance(recipient), 0n);
      const s0 = await flow.summonOpen(key);
      assert.equal(s0.status, "unclaimed");
      assert.equal(s0.current.amount, GHOST);
      if (s0.wait) {
        assert.match(s0.wait.message, new RegExp(`is not yet ${SETTLE_DEPTH} blocks deep`), "the plain settle line");
        assert.equal(s0.wait.from, commitBlock + SETTLE_DEPTH);
        console.log(`the Summon waits for the settle: ${s0.wait.message}`);
      } else {
        assert.ok(s0.cover.height >= commitBlock, "against a settled root that holds the coin");
      }
      const reveal = await flow.summonReveal({ amount: "0.25", recipient });
      const left = GHOST - GHOST / 4n - reveal.fee;

      const revealReceipt = await rpc("eth_getTransactionReceipt", [reveal.txHash]);
      assert.equal(revealReceipt.status, "0x1");
      assert.equal(revealReceipt.type, "0x50", "a private transaction");
      assert.deepEqual(sentSeen.reveal, { txHash: reveal.txHash, out: GHOST / 4n }, "shown Sent with the amount and hash");
      assert.equal(reveal.stage, "done");
      assert.equal(reveal.block, Number(BigInt(revealReceipt.blockNumber)), "Done at the reveal's own block");
      // Log data of the version 2 ordinary reveal (spec 10, section 4): tree
      // index (4), position (4), remainder (32), the 380-byte remainder note
      // of note version 3 (380), recipient (20), out (32).
      const revealLog = fromHex(revealReceipt.logs[0].data);
      assert.equal(revealLog.length, 472, "the version 2 reveal log");
      const remainder = toHex(revealLog.slice(8, 40));
      const remainderNote = revealLog.slice(40, 420);
      assert.ok(
        remainderNote.slice(156).some((b) => b !== 0),
        "the remainder's note is a whole 380-byte note, not a 156-byte one zero-padded",
      );
      assert.equal(toHex(revealLog.slice(420, 440)), recipient);
      assert.equal(BigInt(toHex(revealLog.slice(440, 472))), GHOST / 4n);
      assert.equal(await balance(recipient), GHOST / 4n, "the recipient holds what was revealed");
      tree = await chainTree();
      assert.ok(tree.markers.includes(marker), "the coin's marker is spent");
      assert.ok(tree.leaves.includes(remainder), "the remainder's leaf is in the coin tree");
      assert.equal(tree.salts[tree.leaves.indexOf(remainder)], null, "a remainder's salt is only in its note");
      // The tree stores the remainder's 380-byte note as the log carries it.
      assert.equal(
        tree.notes[tree.leaves.indexOf(remainder)],
        toHex(remainderNote),
        "the remainder's 380-byte note is read back with its leaf",
      );
      let s = flow.state.summon;
      assert.equal(s.status, "unclaimed", "still unclaimed after a partial reveal");
      assert.equal(s.current.number, 1n);
      assert.equal(s.current.amount, left, "the remainder is the coin less what went out and the fee");

      // The remainder is the newest coin and nobody commits after it: it
      // waits only for its own block to be 2 deep.
      if (s.wait) {
        assert.match(s.wait.message, new RegExp(`is not yet ${SETTLE_DEPTH} blocks deep`), "the plain settle line");
        assert.equal(s.wait.from, reveal.block + SETTLE_DEPTH);
      }
      await waitSettledAfter(reveal.block, reveal.txHash);

      // --- Claim: the remainder to a new key, with no other commit ---
      const newKey = await flow.claimStart();
      const claimPositions = flow.claimSaved();
      const claimed = await flow.claimCheck(answersFor(newKey, claimPositions));
      assert.equal(claimed.ok, true);
      assert.ok(claimed.amount > 0n && claimed.amount < left, "the claim pays its fee from the remainder");
      const claimReceipt = await rpc("eth_getTransactionReceipt", [claimed.txHash]);
      assert.equal(claimReceipt.status, "0x1");
      assert.equal(claimReceipt.type, "0x50");
      assert.deepEqual(sentSeen.claim, { txHash: claimed.txHash, amount: claimed.amount }, "shown Sent with the amount and hash");
      assert.equal(claimed.block, Number(BigInt(claimReceipt.blockNumber)), "Done at the claim's own block");
      const claimLog = fromHex(claimReceipt.logs[0].data);
      assert.equal(claimLog.length, 472, "a claim is a version 2 reveal too");
      assert.equal(toHex(claimLog.slice(420, 440)), "0x0000000000000000000000000000000000000000");
      assert.equal(BigInt(toHex(claimLog.slice(440, 472))), 0n, "a claim sends nothing out");
      tree = await chainTree();
      assert.ok(tree.leaves.includes(toHex(claimLog.slice(8, 40))), "the claimed coin's leaf is in the coin tree");
      assert.equal(await balance(recipient), GHOST / 4n, "the claim leaves the recipient's balance as it was");

      // Every confirmation above came from the page's own header chain.
      assert.equal(flow.state.chainRefused, null, "the node's chain passed the proof-of-work check");

      // The old key shows claimed, the new key holds the claimed amount.
      s = await flow.summonOpen(key);
      assert.equal(s.status, "claimed");
      s = await flow.summonOpen(newKey);
      assert.equal(s.status, "unclaimed");
      assert.equal(s.current.amount, claimed.amount);
      flow.summonClose();
      // The account sent the commit, type 0x52, and nothing else: one
      // wallet, no second one.
      assert.equal(BigInt(await rpc("eth_getTransactionCount", [TEST_WALLET_ADDRESS, "latest"])), 1n);
    } catch (err) {
      console.error(`--- last lines of geth's log ---\n${node.tail()}`);
      throw err;
    }
  });
}

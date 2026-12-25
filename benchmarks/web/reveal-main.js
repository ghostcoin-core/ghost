// Page side of the real coin reveal benchmark (reveal.html): the same
// environment fields and records as main.js, for the prover of
// benchmarks/reveal in reveal-worker.js. It also keeps every proof and its
// public fields, as lines for ghost-reveal-verify, so each proof made here can
// be verified again natively. No dependencies.

import { $, initPage, recordText, runSettings, save } from "./page.mjs";

// The worker the page runs: reveal-worker.js, or the one the page names
// (app-reveal.html runs the web app's modules), with the choices in the
// page's address, e.g. ?build=wasm-threads&statement=salted-coin-reveal.
const WORKER = document.body.dataset.worker || "./reveal-worker.js";
const QUERY = Object.fromEntries(new URLSearchParams(location.search));
const records = [];
// One line per proof: <label> TAB <public fields, hex> TAB <proof, hex>.
const proofLines = [];
self.revealProofLines = proofLines;

function run() {
  const settings = runSettings(WORKER !== "./app-reveal-worker.mjs");
  if (!settings) return;
  const { warm, seed } = settings;
  const base = page.sessionFields();
  const worker = new Worker(new URL(WORKER, import.meta.url), { type: "module" });
  let expected = warm + 1;
  $("run").disabled = true;
  $("status").textContent = "running…";
  $("status").className = "";

  const finish = (text, cls) => {
    $("status").textContent = text;
    $("status").className = cls;
    $("download").disabled = records.length === 0;
    $("download-proofs").disabled = proofLines.length === 0;
    worker.terminate();
  };

  worker.onmessage = (ev) => {
    const msg = ev.data;
    if (msg.type === "record") {
      const r = { ...base, ...msg.record, cpu_pressure: page.pressure };
      if (msg.proof) {
        r.proof_label = `${r.device_class}-session${r.session}-run${r.run_index}`;
        proofLines.push(`${r.proof_label}\t${msg.proof.reveal}\t${msg.proof.proof}`);
      }
      records.push(r);
      page.addRow(r);
      page.render();
      expected -= 1;
      if (r.outcome === "refused") {
        finish(`refused: ${r.reason}`, "warn");
      } else if (expected === 0) {
        finish("session complete", "ok");
      }
    }
  };
  worker.onerror = (ev) => {
    // The worker died (for instance the browser killed it); the remaining
    // runs of the session are recorded as killed.
    for (let i = warm + 1 - expected; i <= warm; i += 1) {
      const r = {
        ...base,
        statement: QUERY.statement || "coin-reveal",
        run_index: i,
        run_kind: i === 0 ? "cold" : "warm",
        outcome: "killed",
        reason: ev.message || "worker error",
      };
      records.push(r);
      page.addRow(r);
    }
    page.render();
    finish("worker stopped", "warn");
  };
  worker.postMessage({
    type: "run",
    witnessSeed: seed,
    sameKey: !$("newkey").checked,
    warm,
    query: QUERY,
  });
}

function download() {
  const first = records[0] || {};
  save(recordText(records), "application/x-ndjson", `${first.device_class}-coin-reveal-session${first.session}.jsonl`);
}

function downloadProofs() {
  const first = records[0] || {};
  save(proofLines.join("\n") + "\n", "text/plain", `${first.device_class}-coin-reveal-session${first.session}.proofs`);
}

const page = await initPage(records, run, download);
$("download-proofs").addEventListener("click", downloadProofs);

// Page side of the benchmark: collects the environment fields, starts the
// worker, and turns the worker's measurements into one JSON record per proof.
// No dependencies.

import { $, initPage, recordText, runSettings, save } from "./page.mjs";

const records = [];

function run() {
  const settings = runSettings();
  if (!settings) return;
  const { warm, seed } = settings;
  const candidate = $("candidate").value;
  const logBlowup = Number($("blowup").value);
  const base = page.sessionFields();
  const worker = new Worker(new URL("./worker.js", import.meta.url), { type: "module" });
  let expected = warm + 1;
  $("run").disabled = true;
  $("status").textContent = "running…";
  $("status").className = "";

  const finish = (text, cls) => {
    $("status").textContent = text;
    $("status").className = cls;
    $("download").disabled = records.length === 0;
    worker.terminate();
  };

  worker.onmessage = (ev) => {
    const msg = ev.data;
    if (msg.type === "record") {
      const r = { ...base, ...msg.record, cpu_pressure: page.pressure };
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
        hash_candidate: candidate,
        log_blowup: logBlowup,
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
    candidate,
    logBlowup,
    witnessSeed: seed,
    sameKey: !$("newkey").checked,
    warm,
    threadsAvailable: page.env.threads_available,
    simdAvailable: page.env.simd_available,
  });
}

function download() {
  const first = records[0] || {};
  save(recordText(records), "application/x-ndjson", `${first.device_class}-${first.hash_candidate}-2^${first.log_blowup}-session${first.session}.jsonl`);
}

const page = await initPage(records, run, download);

import assert from "node:assert/strict";
import { test } from "node:test";
import { recordText } from "./page.mjs";
import { outcomeOf } from "./worker-utils.mjs";

test("only allocation failures count as out of memory", () => {
  assert.equal(outcomeOf(new RangeError("Maximum call stack size exceeded")), "failed");
  assert.equal(outcomeOf(new WebAssembly.RuntimeError("memory access out of bounds")), "failed");
  assert.equal(outcomeOf(new RangeError("Array buffer allocation failed")), "out_of_memory");
  assert.equal(outcomeOf(new Error("out of memory")), "out_of_memory");
});

test("page validation, session settings and exports", async (t) => {
  const fields = {};
  const element = () => ({
    value: "",
    get valueAsNumber() { return this.value === "" ? NaN : Number(this.value); },
    addEventListener(name, fn) { this[name] = fn; },
    querySelector() { return this; },
    appendChild() {},
  });
  let worker;
  globalThis.self = {};
  globalThis.location = { search: "" };
  globalThis.document = {
    body: { dataset: {} },
    getElementById: (id) => fields[id] ??= element(),
    createElement: element,
  };
  globalThis.Worker = class {
    constructor() { worker = this; }
    postMessage(job) { this.job = job; }
    terminate() { this.stopped = true; }
  };
  t.after(() => {
    for (const key of ["self", "location", "document", "Worker"]) delete globalThis[key];
  });

  for (const entry of ["main.js", "reveal-main.js"]) {
    worker = null;
    await import(`./${entry}`);
    const set = (id, value) => { document.getElementById(id).value = value; };
    fields.run.disabled = false;
    for (const [warm, seed] of [[1.5, 0], [-1, 0], [2 ** 53, 0], [0, -1], [0, 2 ** 32], [0, 0.5]]) {
      set("warm", warm);
      set("seed", seed);
      fields.run.click();
      assert.equal(worker, null);
      assert.equal(fields.run.disabled, false);
      assert.equal(fields.status.className, "warn");
    }
    set("warm", 0);
    set("seed", 4294967295);
    set("candidate", "original");
    set("blowup", 3);
    set("session", 1);
    fields.session.change();
    fields.run.click();
    assert.equal(worker.job.witnessSeed, 4294967295);
    assert.equal(worker.job.sameKey, false);
    if (entry === "main.js") {
      set("candidate", "changed");
      set("blowup", 4);
      worker.onerror({ message: "stopped" });
      const record = JSON.parse(fields.records.textContent);
      assert.equal(record.hash_candidate, "original");
      assert.equal(record.log_blowup, 3);
      assert.equal(record.outcome, "killed");
      set("footprint", 1.5);
      const text = recordText([record]);
      assert.ok(text.endsWith("\n"));
      assert.equal(JSON.parse(text).process_peak_memory_bytes, 1572864);
      assert.equal(record.process_peak_memory_bytes, undefined);
    } else {
      worker.onmessage({ data: {
        type: "record", record: { run_index: 0, outcome: "completed" }, proof: { reveal: "aa", proof: "bb" },
      } });
      assert.equal(fields.status.className, "ok");
      assert.match(self.revealProofLines[0], /-session1-run0\taa\tbb$/);
    }
    assert.ok(worker.stopped);
  }
});

for (const [name, body] of [
  ["invalid", "invalid"],
  ["missing-exports", Uint8Array.of(0, 97, 115, 109, 1, 0, 0, 0)], // Valid empty WASM module.
]) {
  test(`reveal module (${name}) posts a terminal refusal`, async (t) => {
    const messages = [];
    globalThis.self = { postMessage: (msg) => messages.push(msg) };
    t.after(() => { delete globalThis.self; });
    t.mock.method(globalThis, "fetch", async () => new Response(body, { headers: { "Content-Type": "application/wasm" } }));
    await import(`./reveal-worker.js?${name}`);
    await self.onmessage({ data: { type: "run", warm: 2 } });
    assert.equal(messages.length, 1);
    assert.equal(messages[0].type, "record");
    assert.equal(messages[0].record.outcome, "refused");
    assert.ok(messages[0].record.reason);
  });
}

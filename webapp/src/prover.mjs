// The page's side of the worker interface (worker-core.mjs): one promise per
// request, with the worker's progress stages passed to a callback.

// How long one request waits for the worker's answer, in milliseconds. A
// worker that errs without answering, or is stuck, fails the request after
// this instead of holding the page forever, as REQUEST_TIMEOUT_MS bounds
// every request to the node (rpc.mjs).
export const WORKER_TIMEOUT_MS = 120000;

// The message a request fails with when the worker did not answer in time.
export const WORKER_TIMEOUT = "the worker did not answer in time";

// Whether `err` is a request that failed because the worker did not answer
// in time: nothing is known of what it was asked, so it says nothing about
// the chain.
export function isWorkerTimeout(err) {
  const message = String((err && err.message) || "");
  return message.startsWith(WORKER_TIMEOUT) || message === `the worker stopped: ${WORKER_TIMEOUT}`;
}

// `port`: { post(message), listen(handler), terminate(), onTimeout?() }. Every request
// fails after `timeoutMs` without the worker's answer; a progress reply is
// not an answer, and an answer after that is ignored.
export function createProver(
  port,
  { timeoutMs = WORKER_TIMEOUT_MS, setTimer = setTimeout, clearTimer = clearTimeout } = {},
) {
  let next = 0;
  let generation = 0;
  const pending = new Map();
  const settle = (id) => {
    const entry = pending.get(id);
    if (!entry) return null;
    pending.delete(id);
    clearTimer(entry.timer);
    return entry;
  };
  port.listen((reply) => {
    const id = reply && reply.id;
    const open = pending.get(id);
    if (!open) return;
    if (reply.type === "progress") {
      open.onProgress(reply.stage);
      return;
    }
    const entry = settle(id);
    if (reply.type === "result") entry.resolve(reply.result);
    else entry.reject(new Error(reply.message));
  });
  return {
    get generation() {
      return generation;
    },
    request(op, args = {}, onProgress = () => {}) {
      next += 1;
      const id = next;
      return new Promise((resolve, reject) => {
        const timer = setTimer(() => {
          const entry = settle(id);
          if (!entry) return;
          entry.reject(new Error(`${WORKER_TIMEOUT} (${op}, ${timeoutMs / 1000} s)`));
          port.onTimeout?.();
        }, timeoutMs);
        pending.set(id, { resolve, reject, onProgress, timer });
        try {
          port.post({ id, op, args });
        } catch (err) {
          settle(id);
          throw err;
        }
      });
    },
    // The worker died (the browser can stop one that runs out of memory):
    // every open request fails with this message.
    fail(message) {
      generation += 1;
      for (const id of [...pending.keys()]) settle(id).reject(new Error(`the worker stopped: ${message}`));
    },
    terminate() {
      this.fail("closed");
      port.terminate();
    },
  };
}

// The browser worker, as a module worker from the same origin.
export function browserProver() {
  let worker;
  let receive;
  function discard(message) {
    const current = worker;
    worker = null;
    current.terminate();
    prover.fail(message);
  }
  function start() {
    const current = new Worker(new URL("./worker.mjs", import.meta.url), { type: "module" });
    current.onmessage = (event) => {
      if (worker === current) receive(event.data);
    };
    current.onerror = (event) => {
      if (worker === current) discard(event.message || "worker error");
    };
    return current;
  }
  const prover = createProver({
    post(message) {
      worker ??= start();
      worker.postMessage(message);
    },
    listen(handler) {
      receive = handler;
    },
    // A worker blocked in Wasm cannot receive a failed thread's error.
    onTimeout: () => discard(WORKER_TIMEOUT),
    terminate: () => worker?.terminate(),
  });
  worker = start();
  return prover;
}

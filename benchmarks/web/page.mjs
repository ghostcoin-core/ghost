// Shared browser measurements and record display for the benchmark pages.
export const $ = (id) => document.getElementById(id);

const DEVICE_LABELS = {
  "mac-studio": "Mac Studio (Apple M5 Max, 64 GB)",
  "emulated-phone": "emulated mid-range phone, not a real device",
};

// A minimal module that uses a v128 instruction: valid only with SIMD.
const SIMD_PROBE = new Uint8Array([
  0, 97, 115, 109, 1, 0, 0, 0, 1, 5, 1, 96, 0, 1, 123, 3, 2, 1, 0, 10, 10, 1, 8, 0,
  65, 0, 253, 15, 253, 98, 11,
]);

async function collectEnvironment() {
  const out = {
    user_agent: navigator.userAgent,
    logical_cores: navigator.hardwareConcurrency ?? null,
    cross_origin_isolated: self.crossOriginIsolated === true,
    shared_array_buffer: typeof SharedArrayBuffer !== "undefined",
    simd_available: WebAssembly.validate(SIMD_PROBE),
    device_memory_gb: navigator.deviceMemory ?? null,
  };
  out.threads_available = out.cross_origin_isolated && out.shared_array_buffer;
  if (navigator.userAgentData?.getHighEntropyValues) {
    const hints = await navigator.userAgentData.getHighEntropyValues([
      "fullVersionList", "platform", "platformVersion", "architecture", "model",
    ]);
    const chrome = (hints.fullVersionList || []).find((b) => b.brand === "Google Chrome");
    out.chrome_build = chrome ? chrome.version : null;
    out.os = `${hints.platform} ${hints.platformVersion} (${hints.architecture})`;
  } else {
    out.chrome_build = null;
    out.os = navigator.platform;
  }
  return out;
}

function bytes(n) {
  return n == null ? "-" : `${(n / (1 << 20)).toFixed(1)} MiB`;
}

export function save(text, type, name) {
  const blob = new Blob([text], { type });
  const a = document.createElement("a");
  a.href = URL.createObjectURL(blob);
  a.download = name;
  a.click();
  URL.revokeObjectURL(a.href);
}

export function recordText(records) {
  const footprint = Number($("footprint").value);
  const lines = records.map((r) => {
    const out = { ...r };
    if (footprint > 0) out.process_peak_memory_bytes = Math.round(footprint * (1 << 20));
    return JSON.stringify(out);
  });
  return lines.join("\n") + "\n";
}

export function runSettings(usesSeed = true) {
  const warm = $("warm").valueAsNumber;
  const seed = $("seed").valueAsNumber;
  if (!Number.isSafeInteger(warm) || warm < 0) {
    $("status").textContent = "Enter a nonnegative whole number of warm runs.";
  } else if (usesSeed && (!Number.isInteger(seed) || seed < 0 || seed > 4294967295)) {
    $("status").textContent = "Enter a whole witness seed from 0 to 4294967295.";
  } else {
    return { warm, seed };
  }
  $("status").className = "warn";
  return null;
}

export async function initPage(records, run, download) {
  let pressure = null;

  // Chrome's Compute Pressure API is the closest thing to a thermal state a
  // page can read; recorded when available.
  async function watchPressure() {
    if (!("PressureObserver" in self)) return;
    try {
      const observer = new PressureObserver((changes) => {
        pressure = changes[changes.length - 1].state;
      });
      await observer.observe("cpu");
    } catch (_) {
      pressure = null;
    }
  }

  function addRow(r) {
    const tr = document.createElement("tr");
    const cells = [
      `${r.run_kind} ${r.run_index}`,
      r.outcome,
      r.proving_ms == null ? "-" : `${(r.proving_ms / 1000).toFixed(3)} s`,
      r.verification_ms == null ? "-" : `${r.verification_ms.toFixed(1)} ms`,
      r.proof_bytes ?? "-",
      bytes(r.peak_wasm_memory_bytes),
    ];
    for (const c of cells) {
      const td = document.createElement("td");
      td.textContent = c;
      tr.appendChild(td);
    }
    $("runs").querySelector("tbody").appendChild(tr);
  }

  function render() {
    $("records").textContent = records.map((r) => JSON.stringify(r)).join("\n");
  }

  function sessionFields() {
    const device = $("device").value;
    return {
      device_class: device,
      device: DEVICE_LABELS[device],
      cpu_throttling: device === "emulated-phone" ? "DevTools CPU throttling 4x" : "none",
      session: Number($("session").value),
      repository_commit: $("commit").value || "unknown",
      counts_toward_target: true,
      ...env,
    };
  }

  $("seed").value = crypto.getRandomValues(new Uint32Array(1))[0];
  $("newkey").checked = Number($("session").value) % 2 === 1;
  $("session").addEventListener("change", () => {
    $("newkey").checked = Number($("session").value) % 2 === 1;
  });
  const env = await collectEnvironment();
  await watchPressure();
  const warnings = [];
  if (!env.cross_origin_isolated) warnings.push("page is not cross-origin isolated: serve it with serve.py");
  if (!env.simd_available) warnings.push("WebAssembly SIMD is not available");
  $("env").textContent = JSON.stringify(env, null, 2) + (warnings.length ? `\n\n${warnings.join("\n")}` : "");
  $("run").addEventListener("click", run);
  $("download").addEventListener("click", download);
  return { env, addRow, render, sessionFields, get pressure() { return pressure; } };
}

# Browser proof benchmark harness

The harness for [the benchmark plan](../docs/benchmarks/plan.md): the coin
reveal statement in Plonky3, the security gate, the correctness checks, a
browser page that measures proving inside a background worker, and the
summary that turns raw records into the results table and the verdict.

Soundness comes first. Only configurations that pass the historical benchmark
security gate (128 bits under `p3-security`'s conjectured random-words bound,
ePrint 2025/2010 §1.5, zero-knowledge mode on; note that the up-to-capacity
proximity-gap conjecture was disproved in November 2025, ePrint 2025/2046, and
production proofs in `proofs/src/stark.rs` gate on >= 128 proven classical /
>= 64 proven quantum bits) are built at all; speed decides among those.

## Layout

| Path | What it is |
|---|---|
| `Cargo.toml`, `Cargo.lock` | Workspace; every Plonky3 crate pinned to one revision |
| `prover/` | Package `ghost-bench`: the statement for both hash candidates, the zero-knowledge configurations, the security gate, the native runner |
| `prover/tests/correctness.rs` | The correctness checks of the plan's Method step 1 |
| `prover/src/bin/ghost-bench-verify.rs` | Verification time and memory for a valid proof and worst-case invalid ones ([verification path](../docs/benchmarks/verification-path.md)) |
| `verify-ffi/` | Package `ghost-verify-ffi`: a C interface to the verifier, and a Go program in `verify-ffi/go/` that calls it through cgo |
| `wasm/` | Package `ghost-bench-wasm`: WebAssembly exports to prove and verify in a worker |
| `web/` | The page (`index.html`, `main.js`), the worker (`worker.js`) and `serve.py`, which serves them cross-origin isolated |
| `reveal/` | Package `ghost-reveal-bench`, its own workspace: the real coin reveal prover of `../proofs`, unchanged, as plain WebAssembly exports for a worker, and `ghost-reveal-verify`, which verifies natively the proofs made in the browser |
| `web/reveal.html`, `web/reveal-main.js`, `web/reveal-worker.js` | The page and worker for the real prover, served by the same `serve.py` |
| `summarize.py` | Reads records and prints the table and the verdict |
| `tests/` | Tests for `summarize.py` and `serve.py`, with a small fixture |
| `run.sh` | The one command: build, correctness checks, native reference, summary |

## The one command

```sh
benchmarks/run.sh            # build, correctness checks, native reference, summary
benchmarks/run.sh --web      # also build the browser bundle into web/pkg
benchmarks/run.sh --reveal   # also build the real reveal prover into web/reveal-pkg
```

`--web` installs the pinned `wasm-bindgen` command-line tool into
`benchmarks/.tools` on first use. Records found under
`docs/benchmarks/results/` are summarized together with the native reference;
other record files or folders can be passed as arguments. The native
reference is context only and never counts toward the target.

## Configurations

| Candidate | Hash | Blowups | Note |
|---|---|---|---|
| A | Poseidon2 over BabyBear, width 24 | 2^1, 2^2, 2^3 | Circuit of degree 2 |
| B | Keccak-256 on Plonky3's Keccak-f circuit | 2^2, 2^3 | Degree 3: zero-knowledge mode cannot fit it in a blowup of 2^1, so that configuration is refused and reported as not buildable |

The number of queries in the historical benchmark harness is the smallest that
reaches 128 conjectured bits under `p3-security`'s random-words bound (ePrint
2025/2010 §1.5; not the disproved up-to-capacity conjecture of ePrint
2025/2046) for each configuration, with grinding of at most 16 bits; the gate
re-checks it before every proof made through the library interface.

## A browser session

1. Build the bundle: `benchmarks/run.sh --web`.
2. Serve it: `python3 benchmarks/web/serve.py`, then open
   `http://localhost:8000/` in a fresh Chrome profile with no extensions and
   automatic updates off.
3. For the emulated phone, open DevTools on the tab and set CPU throttling to
   4x before starting. Choose "Emulated mid-range phone, not a real device" on
   the page.
4. Choose the hash candidate, blowup and session number, then run the session
   (one cold run and ten warm runs).
5. While it runs, sample the renderer's footprint with
   `footprint -p <renderer pid>` and enter the peak on the page.
6. Download the records into `docs/benchmarks/results/`, close the tab, rest
   for at least 3 minutes, and continue with the next configuration in the
   interleaved order.

The page records the Chrome build, the logical cores, whether threads and
SIMD were available and used, the module start-up time on the cold run, the
WebAssembly memory after each proof, and the CPU pressure state when Chrome
reports it.

## The real reveal prover

`reveal.html` measures the real coin reveal statement of `ghost-proofs` in
its shipped configuration (decision 0003), not the benchmark statement. Its
results are in [reveal-results.md](../docs/benchmarks/reveal-results.md).

1. Build: `benchmarks/run.sh --reveal --no-native`. The module needs no
   bindings generator: the worker loads it with `WebAssembly.instantiate`.
2. Serve with `python3 benchmarks/web/serve.py` and open
   `http://localhost:8000/reveal.html`. A session is run as above.
3. Download the records and the proofs. Verify every proof natively:
   `benchmarks/reveal/target/release/ghost-reveal-verify <file>.proofs`
   prints one line per proof and exits 1 if any does not verify.

## Builds

The bundle built here is the single-thread build with SIMD; every record
says so (`"build": "wasm-single"`, `"threads_used": false`). The threaded
build additionally needs WebAssembly threads support in the Rust toolchain
(a nightly toolchain rebuilding the standard library with atomics) and a
thread pool in the worker. The page is already served cross-origin isolated
for it.

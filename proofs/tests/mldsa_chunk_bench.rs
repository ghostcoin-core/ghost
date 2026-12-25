//! The benchmark of the ML-DSA-44 chunk proof, on the machine it runs on:
//!
//! ```text
//! env RUSTUP_HOME=/usr/local/rustup RUSTUP_TOOLCHAIN=1.99.1 cargo test --release --locked \
//!     --manifest-path proofs/Cargo.toml --test mldsa_chunk_bench -- --ignored --nocapture
//! ```
//!
//! It names the machine from /proc/cpuinfo, /proc/meminfo and the hostname,
//! counts the Keccak-f\[1600\] permutations and main-trace cells of one
//! verification from the built tables, then builds the key of a chunk of the
//! design's 32 verifications at blowup 2^3 with 96 queries and proves one
//! chunk of 32 valid signatures (the 32-byte known-answer vectors, repeated),
//! printing measured seconds and peak memory (VmHWM) when available.
//! If machine memory is unknown or below the modeled requirement, it skips
//! proving and reports the modeled figure.
//!
//! For 350 public transactions per block (1 million a day), the subtotal is
//! 11 times the measured seconds per chunk. The total also needs the fold time
//! from layers_bench.rs on the same machine. The 11 chunks fill batches of
//! `layers::REVEALS_PER_BATCH` slots, the last one padded.

use std::time::Instant;

use ghost_proofs::layers::{self, LayerShape};
use ghost_proofs::mldsa::{self, SignedTx};

#[path = "support/machine.rs"]
mod machine;
use machine::{GIB, machine, machine_bytes, peak_gib};

/// Public transactions a block holds at 1 million a day, the chunks of 32
/// they fill, and the batches of the chosen shape those chunks fill.
const BLOCK_TXS: usize = 350;
const BLOCK_CHUNKS: usize = BLOCK_TXS.div_ceil(mldsa::DESIGN_CHUNK);
const BLOCK_BATCHES: usize = BLOCK_CHUNKS.div_ceil(layers::REVEALS_PER_BATCH);

#[path = "support/vectors.rs"]
mod vectors;
use vectors::hash_vectors;

#[test]
#[ignore = "the benchmark: run with -- --ignored --nocapture"]
fn chunk_benchmark() {
    let memory = machine_bytes();
    println!("machine: {} (from /proc/cpuinfo and /proc/meminfo)", machine(memory));
    let cost = mldsa::verification_cost(mldsa::TX_HASH_BYTES);
    println!(
        "per verification: {} Keccak-f[1600] permutations and {} main-trace cells (measured from the built tables; \
         the design models 101 and 750,000); rows per table {:?}",
        cost.permutations, cost.cells, cost.rows
    );
    let shape = LayerShape::WIDE;
    let t = Instant::now();
    let key = mldsa::chunk_key(mldsa::DESIGN_CHUNK, mldsa::TX_HASH_BYTES, shape).unwrap();
    println!(
        "chunk key of {} verifications: {:.1} s (measured), table heights {:?}, peak {}",
        mldsa::DESIGN_CHUNK,
        t.elapsed().as_secs_f64(),
        key.table_heights(),
        peak_gib()
    );
    let need = key.modeled_prover_bytes() as f64 / GIB;
    if memory.is_none_or(|bytes| need > bytes / GIB) {
        let reason = memory.map_or_else(
            || "machine memory unknown".into(),
            |bytes| format!("more than the machine's {:.1} GiB", bytes / GIB),
        );
        println!("not yet established: seconds per chunk, whose prover needs about {need:.1} GiB (modeled), {reason}");
        println!("not yet established: seconds per block of {BLOCK_TXS} transactions, which needs the chunk first");
        return;
    }
    let base = hash_vectors();
    let txs: Vec<SignedTx> = (0..mldsa::DESIGN_CHUNK).map(|i| base[i % base.len()].clone()).collect();
    let binding = layers::Binding {
        chain_id: *b"testnet1",
        protocol_version: [0, 2],
        statement_version: 2,
    };
    let t = Instant::now();
    let proof = mldsa::prove_chunk(&key, &binding, 0, &layers::START_DIGEST, &txs, [1; 32]).unwrap();
    let secs = t.elapsed().as_secs_f64();
    println!(
        "chunk of {}: {secs:.1} s (measured), a proof of {} bytes, peak {} (modeled prover memory {need:.1} GiB)",
        mldsa::DESIGN_CHUNK,
        proof.len(),
        peak_gib()
    );
    let values: Vec<_> = txs.iter().map(SignedTx::public_values).collect();
    mldsa::verify_chunk(&key, &binding, 0, &layers::START_DIGEST, &values, &proof).unwrap();
    println!(
        "{BLOCK_CHUNKS} chunks of a block: {:.1} s (a product of the measured seconds per chunk); seconds per block \
         adds the fold of the recursion benchmark over {BLOCK_BATCHES} batches of {} slots, not yet established on \
         this machine (layers-results.md)",
        BLOCK_CHUNKS as f64 * secs,
        layers::REVEALS_PER_BATCH
    );
}

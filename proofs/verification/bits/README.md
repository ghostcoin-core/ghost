# Canonical bits in recursive verification

A verifier using a few bits of a value still has to check the whole
value. Otherwise the same field element could be given different bit
strings. Here the column for each requested bit is fixed by the input,
even when the circuit only requests one output.

Run `scripts/check-spend-once.sh --openings` at the repository root with
the [opening check prerequisites](../openings.md). The runner tests
the current Rust library and the exact library selected by the node
separately. Both must produce the checked [equations](BitEquations.lean).
The checks run in temporary directories and leave the proof libraries
and the network rules unchanged.

## Correspondence to the evaluator

[The Rust check](../project-bits.rs) evaluates the actual bit table with
a symbolic builder. It matches all 31 bit assertions, checks the helper
equality, exports the guard and input polynomial, and checks the shapes,
counts, flags, identifiers and zero coefficients of all 32 wire messages.
It also builds 320 real rows per library, covering every requested width
from zero to 31 at ten values, and compares the fixed and witness matrices,
padding cells, exposed wires and the recombined extension value.

* [BitRows](BitRows.lean) and [CanonicalBits](CanonicalBits.lean) prove
  both directions of the row condition for field representatives. Each
  bit is zero or one. When the top four bits are set, the bottom 27 must
  be zero. This permits exactly the integers from 0 through 2013265920.
* [BitPositions](BitPositions.lean) and [BitEncoding](BitEncoding.lean)
  show that every such input has exactly one assignment on the 32 main
  columns. Reading column `i` gives the low bit after a shift by `i`.
* [BitRoute](BitRoute.lean) tracks which outputs a fixed row enables
  and why padding produces no wire traffic. The value is carried in the
  first coefficient, with seven zeros. [BitJoin](BitJoin.lean) checks
  the reverse multiply-add order, including every modular reduction.
  Rejoining the first `k` wires gives the input modulo `2^k`. All 31
  together give the original input.
* [BitSamples](BitSamples.lean) and the false claims in [the kernel
  runner](check.py) exercise the endpoints, bit order and a partial read.

The Lean result is local to this table, given canonical field
representatives, the indicated fixed columns and matching wire values.
The symbolic translation, the base embedding in the extension field
and the compiler are trusted. The matrix tests give finite evidence for
the circuit builder. Global lookup consistency, proof system soundness
and signature security remain separate obligations.

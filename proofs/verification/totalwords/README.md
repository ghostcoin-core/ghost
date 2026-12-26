# Stored totals and reveal budgets

This package connects the pinned node's three totals to the [supply model](../chain/README.md),
[escrow transitions](../policy/README.md) and [extracted Go and Rust helpers](../codeproofs/README.md).
Run from the repository root with Lean 4.24.0 and the Go toolchain and modules of the selected node.

```sh
scripts/check-ledger.sh --accounts "$NODE"
```

For a standalone run, start with a new work directory and the exact node source at the selected commit.

```sh
cd proofs/verification/totalwords
python3 -B project.py "$NODE" "$WORK"
python3 -B check.py "$WORK"
```

## What is checked

- Four unsigned 64-bit limbs implement addition with carry, subtraction with borrow and comparison.
  The 32-byte big-endian storage representation round-trips in both directions.
  On arbitrary byte lists the Go reader accepts exactly the unique encodings of amounts below
  `2^96`. The Rust high-byte test agrees when paired with the length check.
- Each counter action either produces the corresponding natural-number update or stops.
  A failed sequence or an outer rollback leaves its starting state under the snapshot model.
  Successful updates preserve other storage keys and account for creation, nonce changes and
  empty-account cleanup. Reading the hidden amount is exact when incoming covers outgoing.
- On a retained branch with distinct holders and initial public stock below `2^255`,
  the counter book has a realization by successful helper calls. The supply equation includes
  public stock, hidden value, escrow and retired value. This is an existence result for the book.
  It does not recover the exact call trace of an arbitrary compiled block.
- For consecutive coin, data and policy reveals after that branch, with valid widths and no
  intervening deposits or other postings, the counter checks and writes succeed exactly when
  their combined demand fits the starting hidden amount. Spending the full amount is allowed.
  The next positive demand is refused. Other reasons to refuse a transaction are independent.
- For an opening with a positive output followed by actions on one slot, the proof uses the
  projected Go counter routes in order and the extracted slot functions. It includes the
  reveal fee, payments, recommitments, debits, forfeitures and last remaining amount.
  The model requires the caller's nonce and expected balance checks for debits.
  Encoded slot words can be read back, including after closing.

## Correspondence and limits

The projector pins the Go sources and the selected `uint256` module, reads the relevant Go
declarations and regenerates the arithmetic, access and routing definitions. The code proof
job separately regenerates the shared Go and Rust definitions. The checker imports them,
compiles every local module, checks the reported axiom dependencies and requires the named
results. It checks modified projections against their own examples and rejects unsupported
source forms and false claims.

The Go overlay checks 326 wire inputs, 1,032 counter operations on a real state database,
two failures on the second posting and a file-backed reopen. Lean replays 52 selected
counter observations. A six-stage policy fixture compares slot fields, all eight stored
words, counter balances, hidden amount and destination balance after each stage.
It calls the opening and fee helpers directly and reloads the final committed root.

This is a source-linked model. It trusts projection and correspondence, 64-bit Go and Rust
primitive and compiler behavior, storage and journal semantics and complete input histories.
It assumes the relevant non-accounting checks succeed, including proof acceptance, ownership,
destination and tree checks. Database faults, cryptographic assumptions and the correctness
of the full binaries remain outside these results.

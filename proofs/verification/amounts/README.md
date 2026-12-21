# Which ordinary coin amounts fit

[The two directions](ActiveGates.lean) give an exact answer for the
ordinary v2 amount constraints. For any four natural numbers, the
projected fields and rows exist with those exact amounts if and only if

```text
input < 2^96
input = payout + change + fee
```

The forward direction uses [the conservation theorem](../Conservation.lean).
For the converse, the proof builds the public and private amount cells
for **every** split satisfying the two conditions. This rules out an
empty arithmetic model and a model that only works for small numbers.

## From amounts to the evaluator

1. [ColumnCarry.lean](ColumnCarry.lean) compares the quotient of the sum
   with the sum of the three quotients at each base-65536 position.
   The difference is a carry of zero, one or two. Two exclusive binary
   columns represent it. There is no carry into the first limb or out
   of the last one.
2. [ByteCells.lean](ByteCells.lean) reads a big-endian word back from
   all 32 bytes. It reconstructs each byte from its eight bits and each
   limb from its two bytes.
3. [MakeTrace.lean](MakeTrace.lean) places those cells. The
   [side conditions](SideConditions.lean) and
   [six first-row equations](AllEquations.lean) follow for the given
   field and offsets. [ExactAmounts.lean](ExactAmounts.lean) also shows
   uniqueness of change and rejects increasing any one part while
   keeping the others and the input fixed.
4. [ConstantColumns.lean](ConstantColumns.lean) fills the high bytes
   required at other rows in the same columns. [ActiveGates.lean](ActiveGates.lean)
   checks the 256 bit columns, ten carry bits and five exclusion rules
   across all 2048 rows. It checks the high-byte literals, selected limb
   ties, all transitions of the twelve limbs, first-row conditions,
   public byte range and canonical field values. It also derives the
   original smaller set of premises from these gates.

[PaymentList.lean](PaymentList.lean) treats any finite list of payouts
and fees. An in-range starting amount can cover the list exactly when
the sum of all payments and fees fits. The ending amount is unique.
Every individual step has the arithmetic witnesses above. Reordering
the list preserves this budget result. It says nothing about reordering
actual signed or proved transactions.

## Reproduction and limits

Run `bash scripts/check-spend-once.sh --openings` from the repository
root. The [Rust check](../project-amounts.rs) reads the evaluator
assertions and periodic columns in the current and node-selected proof
libraries. It verifies the selector positions and all 40,960 pairs of
high-byte selector and value entries per ordinary table. Inactive pairs
must have a zero value. The 82 active pairs are reproduced in
[FixedAmounts.lean](FixedAmounts.lean). The check compares both generated
tables with the committed one before the Lean kernel checks the results.
[Examples](DomainCases.lean) include five successive carries of two,
the maximum amount, overflow and exhaustion. Eight deliberately false
examples must fail to compile for the expected reason.

These are arithmetic witnesses only. For example, a payout of zero
can fit the equations even when the node requires a positive payment.
The proofs do not authorize a withdrawal, link a secret to a commitment,
verify a Merkle path, establish a fee quote or prove that all other
constraints can be satisfied. They rely on the symbolic evaluator,
its extraction and gate interpretation, the canonical public encoding
and the Lean kernel. The procedure never creates a cryptographic proof.

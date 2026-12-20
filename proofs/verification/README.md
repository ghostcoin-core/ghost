# What an ordinary coin reveal can pay

The amount rules in an ordinary v2 reveal conserve value. For every trace
satisfying the checked arithmetic conditions, the following equality holds
over ordinary nonnegative integers, in wei.

```text
input = payout + remainder + fee
```

Each amount is less than 2^96. For any sequence in which the next input
amount equals the prior remainder, the total paid plus the total fees
and the final remainder equal the initial balance. A sequence starting
at zero cannot pay anything. These statements include zero amounts and
the maximum encodable value.

## Reproduce the result

Use Rust 1.99.1 and [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0)
on the command path. From the repository root run

```sh
scripts/check-reveal-conservation.sh
```

The script uses a fresh build directory and the locked Rust dependencies.
It checks that the named Rust test actually ran. Then Lean checks the
three files in order. The script requires all three conclusions to report
only the listed standard Lean axioms. No other Lean package is needed.

The `reveal-conservation` job runs this check on proposed changes and on
the main branch. The Rust library tests also check the evaluator projection
with the parallel feature.

## From the evaluator to the theorem

1. [The Rust test](../src/air/amount_check.rs) runs the symbolic evaluator
   obtained from `Statement::CoinRevealV2.air()`. It reads the actual
   periodic columns, checks the layout and compares the syntax of the
   relevant assertions. The selected trace has 2,048 rows, 3,890 columns
   and 655 public values.
2. It translates the six first-row balance equalities to
   [RevealEquations.lean](RevealEquations.lean) and compares the result
   byte for byte. Only addition, multiplication, field constants, current
   cells and public values are allowed within a side. Reducing each
   whole side modulo the field order preserves its field value.
3. [FieldLaw.lean](FieldLaw.lean) proves the zero product property for
   that order. The range checks run in the Lean kernel.
4. [Conservation.lean](Conservation.lean) proves `Ghost.conservation`,
   `Ghost.sequenceConservation` and `Ghost.emptyCannotPay`. It derives
   byte and carry bounds from the bit equations. Both sides of each
   limb equality are at most 196,607. Hence the equality is exact before
   modular reduction. Combining the six equalities cancels the five
   internal carries. The initial and final carry are zero.

The theorem reads the private words from the amount bytes of rows 120
and 984, and the public payout and fee at offsets 163 and 195. Rows and
offsets start at zero. Its `Satisfies` premise uses canonical field values
and public bytes. The test checks the corresponding bit and high-byte
conditions, selected byte-to-limb ties, transition equalities and
carry restrictions. The transition and first-row gates use their usual
meaning on a satisfying trace. The Rust test and this interpretation of
the side conditions are part of the trusted link. The six equations
themselves are generated from the assertions.

## Limits

The proof starts from the stated trace conditions. It does not establish
that an accepted cryptographic proof has a corresponding trace, that
the input coin belongs to the holder, or that the chain accepted the
right transaction. It does not prove the hash computation, the binding
of the private words to a particular commitment, or that the same
balance cannot be spent on two branches. Matching consecutive balances
is an explicit premise of the sequence result. The Rust compiler,
symbolic builder, extraction code and Lean kernel are trusted. No
conclusion about other transaction types or a running binary follows
from this check alone.

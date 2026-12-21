# Private restore arithmetic

When the node answers a private restore query it adds the products in
each database row before reducing them. Losing an upper word or a carry
would change the answer. [RestoreGrid](RestoreGrid.lean) and
[RestoreRow](RestoreRow.lean) check the complete sum for each of the
2048 coordinates of any well-sized row, given canonical coefficients.

* At most 16384 columns contribute. The worst sum needs 114 bits.
  [RestoreCarry](RestoreCarry.lean) checks both high-word additions,
  including the low-word carry, at every step. The two 64-bit words are
  enough. Reduction keeps the exact remainder and uses a valid divisor
  and high word for each division.
* [RestoreShoup](RestoreShoup.lean) accounts for the intended word wrap
  in the fixed-factor multiplication. One conditional subtraction is
  sufficient. [RestoreStage](RestoreStage.lean) checks the forward and
  inverse pair updates and their ranges. [RestoreIndices](RestoreIndices.lean)
  checks the two-run layout, including unique coverage of each coordinate
  at every stage.
* [RestoreSwitch](RestoreSwitch.lean) checks the two-word shift and
  rounding, then the 28-bit mask. A value just below the modulus can
  round to the next full turn and encode as zero.
* [PublishedModulus](PublishedModulus.lean) verifies a primality
  certificate for the fixed public modulus. The kernel checks the
  reduced powers, coprimality and the lower bound on every nontrivial
  divisor. [WordPair](WordPair.lean) checks the required congruence
  modulo twice the dimension.

## Reproduction and limits

Run `scripts/check-ledger.sh` with the [ledger prerequisites](../policy/README.md).
The [projection](project.py) pins the exact parameter, ring and database
sources in the selected node. A Go test overlay records the compiled
[constants](Parameters.lean) and [observations](RestoreRows.lean).
[The checks](check.py) require the node tests to pass, compare both
generated files and check the Lean conclusions and six false claims.
[The row test](record_test.go) exercises all 16384 columns with a constant
input, compares both accumulated words to independent big integers,
checks the inverse output and switched answer and reuses the same
accumulator for a zero result.

The source pin detects changes that need review. The correspondence of
the Go operations to the Lean definitions is manual. These results
assume the indicated widths, valid slice lengths, canonical input values
and the documented word operations. The transform tests check actual
examples. The kernel proves the pair operations and addressing, leaving
the whole transform identity as a separate question. These checks do
not measure privacy, prove any hardness assumption, or bound the process
memory of a running server.

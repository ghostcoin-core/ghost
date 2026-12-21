# Signature matrix expansion

The signature proof reads five fixed blocks of input for each matrix
entry. Its 35 rows each consume three lanes and consider eight candidates.
The active rows must send the first 256 values below 8380417 in their
original order. For a fixed input these values and the wires they go to
are determined. If more than 24 of the 280 candidates are out of range
there is no completed entry.

## What the proof checks

* [MatrixInput](MatrixInput.lean) recovers the 192 row bits from the
  twelve input limbs. Each candidate is a little-endian three-byte
  group with the highest bit ignored. [CandidateTest](CandidateTest.lean)
  checks the cutoff, including the case of ten high bits set with
  thirteen low bits clear.
* [ExpansionMatrix](ExpansionMatrix.lean) follows the count and done flag
  through the connected rows. [MatrixOutputs](MatrixOutputs.lean) proves
  each required wire receives one value, in order, with no further
  coefficients sent by that entry.
* [ExpansionPadding](ExpansionPadding.lean) checks the padding actually
  written by the builder. This row satisfies all its local equations and
  all thirteen send counts are zero. [ExpansionRow](ExpansionRow.lean)
  proves the same silence for every valid row with disabled fixed columns
  **and the done flag already set**.
* [MatrixBinding](MatrixBinding.lean) makes a separate conditional
  statement about values received on a wire. Given exact message balance
  for the modeled base sends, one value per wire identifier, inclusion of
  all active messages and fewer unit sends than the field order, extra
  sends cannot change the required value.

The evaluator uses the candidate action as its send count. Its fixed
enable column alone does not directly gate those eight sends. The
padding result relies on the done flag. The wire result relies on the
stated global hypotheses. Neither establishes unconditional silence for
every possible trace with zero fixed columns.

## Checking the real implementation

Run `scripts/check-spend-once.sh --openings` with the
[opening check prerequisites](../openings.md). The [Rust test](../project-expand.rs)
checks the structure of all 332 constraints and 13 wire messages and
exports the [shared equations](ExpandEquations.lean) in isolated builds
of the current library and the library selected by the node.

Four complete entries exercise zero, one, eight and 24 rejected values.
The test checks the actual trace, all enabled wire values and counts,
the progress connections and the generated padding. A 25th rejection
triggers the builder's failure and fails the completion constraint.
The [kernel checks](check.py) include five false claims that must fail.

The Lean argument takes matching progress wires, the specified fixed
columns, field representatives and enough address space as assumptions.
The extractor, compiler and interpretation of the input lanes are
trusted. Functionality of the hash supplying those lanes, the global
lookup protocol and the security of the signature scheme are outside
this proof. This check leaves the proof format and verification keys
unchanged.

# Signature hint arithmetic

The proof for a signed public transaction calculates eight coefficients
at a time. Each hint bit selects how to adjust a high part at a rounding
boundary. The result on the output wire must match what the native
verifier would calculate. The next coefficient on the
same wire records how many hints were set.

## Checked claim

For every eight coefficient values from 0 through 8475648 inclusive and
every eight hint bits, there exists an enabled row satisfying the extracted
equations. Every such row with the same input and hint bits gives the
same three 16-bit limbs and the same count. This covers the full canonical
interval through 8380416 and the additional range the witness builder
accepts. The three limbs, in low-first order, encode the eight successive
six-bit results. A zero count implies every coefficient was unadjusted.

[HintRow](HintRow.lean) states the combined result.
[HintDecompose](HintDecompose.lean) defines the signed integer version of
the two operations in [the native verifier](../../src/mldsa/native.rs),
corresponding to algorithms 36 and 40 of
[FIPS 204](https://nvlpubs.nist.gov/nistpubs/fips/nist.fips.204.pdf).
[HintCorrect](HintCorrect.lean) connects each enabled lane to that
definition. The proof checks the equality at the midpoint and the last
high part, the sign of the adjusted low part, and both wrap directions.
[HintExistence](HintExistence.lean) constructs valid cells, including the
auxiliary inverse, so the implication has a witness for every input.
[HintOutput](HintOutput.lean) checks the packing and the count.

## Link to the implementation

Run `scripts/check-spend-once.sh --openings` using the
[opening check prerequisites](../openings.md).
The [Rust test](../project-hint.rs) runs in two isolated builds,
one of the current library and one of the node's pinned library.

* The symbolic builder obtains the real 704 constraints. The test checks
  all bit assertions, recognizes the weighted sums, translates signed
  expressions to Lean with reduction modulo the base field order and
  verifies the two nine-field wire messages. All eight lanes must yield
  the same [equations](HintEquations.lean) in both builds.
* Each build checks the actual witness helper against the native function
  at all 8475649 supported values and both hint settings. Separately,
  it creates 225 rows using the circuit builder and checks every constraint
  and wire coefficient against the generated matrices. It checks the
  disabled padding cells too.
* The [kernel runner](check.py) checks the declared conclusions and
  requires five deliberately false boundary and count claims to fail.

The result assumes field representatives, an enabled row, the specified
input range, and matching wire and hint values. The symbolic translator
and compilation are trusted. Enumerating the Rust functions gives finite
evidence of the implementation link. Authentication of the hints,
other tables, the global lookup argument and signature security are
outside this result.

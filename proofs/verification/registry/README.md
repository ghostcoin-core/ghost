# Which payments does the public root cover?

In the node the root is checked first against the bindings built from
the rest of the block. The node reads the registration again when the
payment runs. A different key at execution cannot silently replace the
one in the verified list.

[The block result](PublicBlock.lean) applies to any number of binding
transactions interspersed with other transactions. If the modeled block
checks pass, every binding transaction has one position in the sole
public root. The root appears before those transactions. The account,
recorded key hash and computed message hash agree in that position.
The checks reject a second root, a missing or empty root when payments
are present, and any leftover approval. An ordinary block with no such
payments needs no public root.

## Two registration reads

* [The cursor](RootCursor.lean) checks each remaining item in order,
  advances exactly once per binding transaction and finishes at the
  list length. This is about positions, even for equal values.
* [The registration proof](LiveBinding.lean) requires a nonzero matching
  key hash, matching transaction hash, and matching declared and recorded
  schemes. Scheme 1 is allowed. Scheme 3 also requires that the cutoff
  is unset or strictly later than the block. The proof uses the scheme
  read at execution. It does not require the scheme itself to have
  remained unchanged since the root.
* [Coverage](RootCoverage.lean) connects the two registry views and
  the checked chain to the exact ordered list given to the verifier.
  Both views must agree on the key hash for every use. This permits
  intermediate changes followed by restoration before execution.

## Reproduce and interpret

Run `bash scripts/check-ledger.sh`. Against the selected node,
[the overlay](record_test.go) exercises all 65,536 scheme numbers in
three roles and exports 200 decisions with different keys, messages
and cutoff heights. Lean checks the same answers. The node's block
tests exercise registration, order and verifier availability using
their own test fixtures. The mathematical example uses a fixed
two-entry approval.

The model assumes a faithful record of the node checks, correct hashing,
registry reads, decoding and prior shape and network checks. The proof
treats the public root verifier as an input. Trust in the signatures
requires separate verification of that implementation and key. The
model proves neither signature validity nor transaction success,
account balances, nonce rules or block finality. Here an approval means
one entry in the verified public list.

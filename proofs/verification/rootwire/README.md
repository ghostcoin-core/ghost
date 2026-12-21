# What gets checked inside a root?

The node prepares a list of reveal inputs or a list of public payment
bindings. The proof library receives a byte string. For each of the two
root paths [the round trip](NetworkOrder.lean) retains the chain, both
versions and every item at its original index.

* The first 11 bytes contain a big-endian chain identifier, a two-byte
  protocol version and a one-byte statement version. Both node inputs
  considered here use version 2 in each position.
* A private bundle item has 655 bytes. These are 623 bytes of public fields for
  the ordinary v2 reveal followed by the 32-byte binding digest.
* A public payment item has 84 bytes. It contains the 20-byte account,
  the 32-byte registered key hash and the 32-byte transaction hash.

[The parser proof](RootFields.lean) checks both directions. An accepted
frame has a positive whole number of items and a count representable in
32 bits. Decoding then re-encoding returns exactly the input bytes.
[The field proof](ProofRoute.lean) identifies each component. A change
to the item list changes the encoding, including a swap of unequal items.

The verifier must select the right key. For example, 55,031 bytes has
the right length for both 84 private entries and 655 public entries.
The little-endian path word of one key cannot satisfy both path checks.
The length bound here is the decoder bound. Capacity, block gas and
acceptance of an actual proof are separate.

## Reproduce

Run `bash scripts/check-ledger.sh` for the [Go encoders](record_test.go).
Run the [opening check](../openings.md#run-the-check) for the Rust and
Lean steps. Both use the same eight saved frames. Each Rust decoder
checks every byte on a round trip, compares public items to the actual
signature chunk input and classifies 7,478 proper prefixes. Some shorter
prefixes are complete messages in their own right.

The [Rust test](../project-root-wire.rs) runs on both library revisions.
The isolated copies expose the private decoder for this test. The source
checks require review on changes to the selected encoders or decoder.
The Lean model takes one byte per list element and assumes faithful
conversion to field elements, a correctly selected key, accurate source
projection and valid input fields. It does not prove the compiler, hash
binding, signature verification or the recursive verifier.

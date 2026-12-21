# What a signed group covers

There is an extra stage for public payments. Up to 32 signature slots
form a chunk, eight chunks fit a group and 29 groups fit a root. A final
shrink carries the result. The selected shape can represent 7,424 active
payments. This is a limit of the proof shape, independent of the block
gas rules.

## Results

* [The byte proof](KeyBytes.lean) checks the four lanes used for key
  identity. Each 16-bit coefficient fixes both bytes in little-endian
  order. The identity in a well-formed slot therefore agrees byte for
  byte with the first 32 bytes of the public key digest.
* [The content proof](SignatureContent.lean) recovers the account,
  registered key hash and transaction hash from the 84 inputs. It also
  checks the 109-byte input to the message hash, including the context
  length, the eleven transaction context bytes and the message.
* [The layer proof](SignatureLayers.lean) uses the existing
  [ordered fold](../layers/README.md). It treats signatures separately
  from private reveals. The slot itself has no layer binding. The key
  and message are inputs to signature verification. The account is in
  the ordered content, and the enclosing proof carries the network.
* For any 16-bit input count that agrees with the proof count,
  [the order theorem](SignedOrder.lean) derives the shape bound. Under
  binding of the compared digests the ordered list matches exactly.
  [Each active slot](ApprovedInput.lean) then has a check on the stated
  key and the correctly framed message.

## Reproduce

Run the [opening check](../openings.md#run-the-check). The
[Rust projection](../project-signatures.rs) runs on both selected
libraries. It checks all 33 prefix lengths against the real arithmetic
builder, 6,144 byte-packing cases and the content and message wiring for
256 synthetic public inputs. In the isolated test builds the code up
to message absorption is taken directly from the verifier function.
The code checks pins for that source and the production shape.

The [nonempty example](SignatureExample.lean) constructs a one-entry
path with three levels of padding. Its acceptance predicate checks one
known message. It uses no real signature.

## Assumptions

This is a conditional result about the inputs and the grouping rules.
It assumes correct signature verification for the given digest and
message, canonical bytes, faithful wiring, valid layer proofs, the
listed algebraic laws and binding for the compared folds. It does not
establish that a public key is registered for an account or prove the
signature verifier, sponge or recursive proof system.

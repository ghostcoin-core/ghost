# From the registry to the signed payment

[The block result](PaymentExecution.lean) connects three checks that
would otherwise end at different boundaries. For a processed block with
public payments, there is one covering root. At every payment position
the executed binding, the decoded input and the content of the verified
slot agree. The account's recorded key equals the key at root creation.
The first 32 bytes of the public key digest match that recorded key.
The signature check uses the transaction hash computed for this payment
and the transaction context bytes.

The account belongs to the ordered root content. The signature input
consists of the public key digest, context and transaction hash. A
network binding belongs to the enclosing proof.

## Why the conditions matter

* [Fields](PaymentBytes.lean) use 20 bytes for an account and 32 for
  each hash. Injectivity requires in-range integers. [The wire
  result](PaymentWire.lean) preserves every occurrence, including
  repetitions, at its own position.
* [The tag](PaymentTag.lean) includes the eight network bytes and
  the versions. [The proof link](PaymentProof.lean) starts from a
  decoded frame, checks the zero initial digest and the full count,
  and applies the four signature layers to the ordered contents.
  The 7,424 bound follows from these layers. It is not a throughput
  prediction or permission to pack that many payments in a block.
* The verifier must select its trusted key, enforce the full proof
  and supply the modeled witnesses. Binding of the two compared
  digest traces, the algebraic operations, signature verification
  and the correspondence to registry reads remain assumptions.
  The proof does not establish signature strength, a security level,
  or the soundness of the underlying proof system.

## Reproduce

Run `scripts/check-spend-once.sh --openings` and
`scripts/check-ledger.sh`. The first compares all 30 public elements
for every recorded root frame in both proof libraries. It recomputes
the end digest by updating one item at a time. Lean also regenerates
the four payment frames from their numeric records and checks exact
bytes. The second regenerates the frames in Go and separately compares
the live registry decisions. The small example verifier only exercises
control flow. Its accepting example is not a verified signature.

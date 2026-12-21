# What one answer proves about a data commitment

A verifier chooses the expected network, chain identifier, fingerprint,
identity and challenge. It chooses the data root at the requested settled
height and the spent-marker root at the tip. It asks the holder a question
without spending anything. A correct answer proves control of **some**
unspent commitment to that fingerprint under the assumptions below.
Another holder can have a different commitment to the same file.

## Acceptance

[HoldView](HoldView.lean) checks both roots. The selected data header
must be available with at least two newer blocks. The tip may advance
if the required roots and network configuration remain the same.
Changing either root or losing settlement invalidates the request.

[HoldEvidence](HoldEvidence.lean) connects the expected public statement
to the circuit rows. It checks the chain and genesis, both roots, verifier,
challenge and fingerprint. Given the current authenticated marker
index, the input is unspent. A retained release or revocation of this input
excludes acceptance against the resulting state. Holding itself leaves
the spend ledger untouched. This result does not identify a particular
leaf to the verifier or prove exclusive control or file availability.

[ChallengeTime](ChallengeTime.lean) requires both clock readings to precede
the deadline. Addition saturates at the maximum 64-bit value. The
expiration boundary is exclusive even if verification started earlier.
[OneAnswer](OneAnswer.lean) proves that success consumes the request and
failure preserves the book. [ChallengeBook](ChallengeBook.lean) bounds
the number of acceptances over an arbitrary sequence by initial unused
requests plus successful issuances, for each challenge value.
[ActiveRequest](ActiveRequest.lean) covers other requests, pruning and
duplicate issuance. [DeadlineQueue](DeadlineQueue.lean) checks that
minimum-first removal keeps exactly the unexpired entries given a correct
queue, deadline index and upper bound.

## Scope and reproduction

This requires a single authoritative book, fresh random challenges, a
monotonic clock, a trusted selected chain and a verifier that supplies
its own expected context. Expired values can be issued again. The
[examples](HoldCases.lean) show why a per-issuance result cannot be
extended to all future uses of identical bytes. The verifier checks one
chain view and reads the clock twice. It does not reread the chain
during that call. As in the [opening proof](../openings.md), verifier
soundness, binding on the compared inputs, authenticated paths and
the history of the selected branch are assumptions.

Use the opening command in the [verification guide](../README.md).
[The comparison](project.py) builds a temporary Rust driver from the
actual book, expiry checks, client verification branch and depth rule.
The driver supplies the clock, decoded headers and proof verdict.
Lean checks all 396 recorded outcomes and book updates. The driver
also compares 20,480 four-step book histories over two identifiers
with a direct reference calculation. Eleven false claims must fail.
The comparison is a regression test of the correspondence between
the implementation and the model. The native tests exercise real
proofs separately.

```sh
cargo test --locked --release --manifest-path client/Cargo.toml \
  --test keep_up_and_reorg -- data_restore::history:: holding_uses_the_settled --test-threads=1
cargo test --locked --release --manifest-path proofs/Cargo.toml \
  --test properties -- hold_challenge_ hold_shipped_verifier_checks_the_proof --test-threads=1
```

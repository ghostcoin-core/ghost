# What a locally selected bundle pays

A bundle can have skipped entries. A skipped entry makes no payment. The
node reserves gas for the **whole** declared count and adds burns from
successful reveals only. `acceptedCoverage` checks this distinction for
arbitrary lists of outcomes. `committedReceipt` relates the sum to the
actual increase of the candidate's gas counter. `replayOfPacked` shows
that removing the local check preserves the selected state for the same
trace. Historical import does not require coverage. A single success at
a positive exact base rate followed by a skip separates the two rules.

Run `bash scripts/check-ledger.sh`, optionally with the path to a local
node repository containing the pinned commit. This runs the slot checks
and the checks below on the same archived node. It changes no chain rules.

## What is checked

* The declared count selects gas even on a skip. Its inverse is exact up
  to the wire maximum. The 30,000,000 limit admits 31 bodies at 29,896,072
  gas. A 32nd requires 30,005,448. One full-rate payment can be short,
  two covered payments suffice in any fitting bundle, and two nonempty
  bundles cannot share the block. These are gas inequalities. Neither the
  232 root slots nor the 1,408-body format says how many reveals a block
  will actually contain.
* A positive-gas quote fits exactly when its total fits. All partial sums
  and the unguarded rounding increment fit. The including base fee has
  to be covered. The burn and tip add to the matched amount, even when
  rising prices use up part or all of the tip. A quote can come only from
  the current window or its immediate predecessor. Those two lookups
  reach back at most seven parents, independent of chain age.
* For a valid quote, multiplying the paid amount by ten and dividing by
  eleven with integer rounding down recovers the exact base part. The
  larger of that value and gas times the including base fee recovers the
  burn. This proves the arithmetic used by the Guard supply test. The
  test still relies on the node's decoded envelopes and receipt fields.
* The scan keeps successful effects in order. It ignores tentative writes
  and charges on state failures. A structural failure, no payer, a short
  burn or a gas refusal leaves the local candidate unchanged. An accepted
  receipt accounts for all reserved gas exactly once. No skip reduces
  its bill. The lookup, fee, width and counter bounds are explicit in
  `Window`, `Fees`, `Match`, `Reserve`, `Candidate` and `Limits`.
* `ProofOwnership` follows the decoder copy through coin, data and policy
  reveals, bundle checks, standalone bundle verification and both bundle
  application paths. Application gives the verifier the private buffer and
  clears the field. This avoids one 1,638,400-byte copy for each complete
  proof that reaches verification. Public checks keep their copy. The
  verifier sees the same bytes and capacity, and may keep and modify its
  argument across any number of subsequent calls.

## What still has to be trusted

The small generator pins the reviewed Go source files, checks the relevant
Go statements and extracts schedule constants. It also reads the root
dimensions from the local Rust source. The Lean control flow is a reviewed
translation. `scanMatches` links the loop to sums and the retained state.
The proof assumes the effect or error classification of each body at the
state where it runs, the native fee arithmetic and overflow flags, valid
decoded inputs, the correct ancestor references, and faithful snapshots
including logs. A successful body must actually debit its stated fee and
credit its tip. These results do not prove the root verifier, EVM,
compiler, storage engine, transaction ordering, or a global fee minimum
for imported blocks.

The ownership model represents each fresh allocation by a new logical
slot. It assumes Go slice copies allocate disjoint storage, the caller keeps
its input stable during decoding, and settlement uses only the independently
decoded fields. `verifierEquivalent` compares calls that reach verification
with identical other inputs, including callbacks that refuse a proof. It
assumes the same verifier behavior for the same bytes and capacity, with no
dependence on memory addresses. The node's `TestAppliedProofOwnership`
checks the actual slices, retained callback arguments, repeated state
updates and refusal paths. `TestPolicyRevealProofOwnership` also checks
both zero and funded policy outputs and the resulting escrow slots.

The gate compares observations from the node with the kernel model,
including both sides of the cover limit, overflows, and the exact inverse
at every wire count. The latter exhaustive check runs in Go. The local
packing test uses the real state database with a test verifier. Lean must
reject counting a skipped body as paid, fitting 32 bodies under the block
maximum, and six false claims about proof ownership and capacity.

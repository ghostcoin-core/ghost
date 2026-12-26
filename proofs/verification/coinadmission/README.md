# Native public coin payments

[PayHistory](PayHistory.lean) links a recovered coin to a public Partial
or Full request, then to an ordinary tracked coin transaction. The client
checks its input again at submission. The two tips, settlement roots and
fee observations can differ. [PayOrigin](PayOrigin.lean) relates the
payout and fee read back from the packet to the amount in an opened note.

## Results

- `approvalIff` characterizes the ordered
  [client checks](../../../client/src/spend.rs). They require the right
  network, tip and chain ID, a settled record, a matching opening,
  a nonzero marker, a successful quote within the ceiling and below
  the input, a nonzero recipient, an available successor number and
  a path. `rejection` gives the first error and calls up to that point.
  `postIff` requires a successful prover response and a nonzero successor
  marker and lookup tag.
- [PayChoices](PayChoices.lean) proves that these public choices implement
  [the existing payment plan](../claim/ClaimPolicy.lean). A partial
  payment needs a payout strictly between zero and the balance after
  fees. Given the other checks, at least two wei must remain after fees
  for any partial payout to be possible. A full payment pays the entire
  remaining balance and creates zero change. `arithmetic` checks both
  subtraction orders in the [builder](../../../client/src/reveal.rs)
  against the 96-bit amount limit. The next number must fit in 64 bits.
- `selectedRoot` uses the [recovery model](../coinrecovery) to prove
  that the chosen root covers this leaf and has at least two newer
  blocks. `replacement` equates a successful second scan with scanning
  the retained prefix and the replacement suffix. The eligibility test
  uses those spends plus the prior saved log. `replacementSpend` rules
  out both a new request and submission of a previously built packet
  against a now-spent record.
- [PayPacket](PayPacket.lean) composes the public fields with the
  [encoder](../revealencoding). `submissionIff` requires the same input,
  a fresh settled record, a successful recheck of the approved fee and
  a proof within the fixed slot. If the selected root changed, the
  original root must still be checked at the original height with two
  newer blocks. `historyToPacket` covers both phases and the exact bytes,
  network and tracking digest.
- `packetBudget` decodes recipient, payout and fee at offsets 107, 127
  and 159 of the 1,638,987-byte packet. The sum of payout, change and
  fee equals the input. `receiptBudget` traces that input to a decoded
  receipt record in a complete scan, including commitment, tree,
  position, height, number and rebuilt marker. For an original commit
  it proves equality to the published amount and salt. For a remainder
  the amount comes from the supplied note opening.

## What is checked

[project.py](project.py) stages the public choices and dispatch, checked
arithmetic, two successor checks, public request fields, post-proof
checks and existing retry methods. [extract.rs](extract.rs) translates
ordered Rust syntax and checks the exact calculation and dispatch
expressions. The full selected excerpts, translation and observations
are pinned. The Rust compiler, extractor and fixture adapters remain
outside the Lean kernel.

[driver.rs](driver.rs) uses synthetic public fields and supplied results.
It records the attempted opening, price, owned input and domain calls,
then the parameter, payout, fee, change and next number at the proof
boundary. It tests revalidation at a later tip, checks every byte of
successful packets and compares the tracking arguments. Lean checks
66 individual cases, their count and order, and seven amount constructor
results including both sides of the 96-bit boundary. Sixteen Rust edits
must change the compiled observations and the expected generated rule.
Eight more edits exercise the source pin. The kernel must reject each
changed rule's corresponding baseline claim and 22 false implications.

The recovery input is decoded receipt data. `Represents` relates the
snapshot to a recovered row and status. Fixed-width identifiers use
unsigned big-endian values. Native field sizes and bounded input amounts
are explicit hypotheses where needed. Ownership, note opening, proof
construction, authentication, root lookup, quote outcomes, randomness
and tracking digests are supplied observations. A built statement must
agree with `handoff`. The synthetic proof bytes exercise the encoder only.
The separate [claim package](../claim) covers the high-level choice to
transfer to a different holder. This check uses no keys or live chain.

## Replay

Run with the repository toolchains and cached dependencies. Use fresh
sibling directories for the two parent checks and this package. The
standalone `ClaimPolicy.lean` is checked directly in the last step.

```sh
set -e
work=$(mktemp -d)
export CARGO_BUILD_JOBS=2 CARGO_NET_OFFLINE=true
cd proofs/verification
for package in coinrecovery revealencoding coinadmission; do
  python3 -B "$package/project.py" "$work/$package"
  python3 -B "$package/check.py" "$work/$package"
done
```

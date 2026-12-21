# One charge across the ways to use a bearer input

The ordinary coin path, policy lock and successful coin entries of a
bundle all charge the same coin marker. A release and a revocation
compete in a separate data account. A policy action uses the counter
of its own escrow slot.

## Result for a selected history

[MixedMarks](MixedMarks.lean) keeps the origin of each retained use
and projects it into the [guard](../SpendOnce.lean). For any marker
with the stated storage preservation property,
[UnifiedUse](UnifiedUse.lean) proves both limits.

```text
initial coin occupancy + ordinary wins + policy wins + bundled wins ≤ 1
initial data occupancy + successful releases + successful revocations ≤ 1
```

This includes a marker charged before the history began. The counts are
per account and marker. Identical bytes in the two different accounts
can have one use each.

[BundleCharges](BundleCharges.lean) uses the [bundle decision](../bundle/Decision.lean)
for local packing or historical execution. A successful body must have
passed the ordinary guard at its preceding retained state. A skipped
body contributes nothing, regardless of tentative writes. A structural
refusal, an all-skipped result or a failed local coverage check keeps no
body charges.

[MixedSteps](MixedSteps.lean) tracks the same history alongside one
escrow lifetime. A retained debit advances the counter even when the
inner call reverts. An outer rollback contributes no action. Nonces are
unique within the slot. [OneLock](OneLock.lean) starts at a policy
opening. The charged coin cannot pay again, including through a bundle.
The nonce equals the number of retained debits, stays below 2^64 and
cannot be replayed after the modeled storage reload. The remaining
value, payments, recommits, debits and forfeiture add up to the original
lock. See the [escrow model](../policy/README.md) for the slot fields.

## Executable checks

Run `scripts/check-ledger.sh` as described in the
[verification guide](../README.md). It uses the same node revision,
policy projection and bundle calculation. The separate opening job
compares the generated marker guard with [MarkerStep](../MarkerStep.lean).

[The node test](record_test.go) calls the selected Go entry points on
in-memory state. For all nine ordered coin pairs and four data pairs, the
first wins. The second must fail on that exact marker and preserve state
and logs. After rolling back the first, the other path must succeed.
A one-body bundle reports a skip and the whole bundle is rejected.
The same test exercises three actions on each of two policies. It checks
the result log, reloads the slot and requires each immediate replay to
fail on its nonce while the state stays unchanged.

[MixedCases](MixedCases.lean) checks the route pairs, skip counts,
remaining amounts and counters against the [saved rows](MixedRows.lean).
The fee split is abstracted for these examples. The total debit comes
from the node. [MixedExample](MixedExample.lean) constructs accepted
histories for a lock with a reverted call and a bundle with a skip.
Seven deliberately false results must fail in Lean.

## Boundary

The test engine skips proof of work and uses the project's test proof
verifier. These tests measure execution semantics. They do not establish
the validity of real proofs or policy availability on a public network.
The source digests trigger re-review when selected files change.
The theorem assumes correct classification, sequential visibility,
proper rollback, successful guard checks, and no unrelated clearing of
the watched slot. It is per marker. Connecting two requests for the
same underlying secret to that marker needs the
[opening assumptions](../openings.md). It makes no guarantee across
different selected histories or unrelated escrow slots.

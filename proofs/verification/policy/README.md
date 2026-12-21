# Conservation for one escrow slot

A policy reveal locks an amount in a slot identified by its marker.
The [history proof](History.lean) accounts for each unit after an
arbitrary sequence of accepted payments, recommits, action debits and
closure. The starting remainder equals the ending remainder plus the
payments, recommits, debits and newly forfeited amount. No sequence can
pay and recommit more than the slot had.

The [ledger proof](Ledger.lean) includes the node's total incoming,
outgoing and escrow counters. It shows what a recommit adds to incoming
and that a transition of this slot preserves the reserve of other slots.
Given adequate starting backing, the remaining hidden value plus escrow,
payouts, action debits and forfeiture equals the opening backing. This
statement isolates the slot operations. Other account credits, unrelated
reveals and the separate reveal fee are outside that projection.

The [storage proof](Storage.lean) checks all eight words. A valid slot
survives encoding and decoding, including at the 96-bit amount boundary.
Closed slots retain the original amount and cannot become empty records.
The marker therefore stays occupied even when its policy data is cleared.
The [balance proof](Balance.lean) compares the one-word amount lookup
with the full decoder, including the zero returned for an absent slot.
After any retained sequence of valid changes, that lookup accounts for
the starting balance less payments, returns, debits and forfeitures.
It cannot replace ownership, existence or open-slot checks.

[An action](Action.lean) first pays its debit and consumes a nonce.
A failed policy call keeps that settlement. A discarded transaction
restores the earlier slot. The proof tracks the two cases separately.
No retained nonce can be consumed again in that slot, including after
reloading the stored words. Zero debit still advances the counter.
Exhaustion rejects another action without wrapping.

[Across distinct markers](Population.lean), the model tracks arbitrarily
interleaved accepted deposits, locks, slot changes and refusals. Starting
empty, the escrow reserve equals the sum of the remaining balances.
Hidden value plus the reserve plus all discharges equals deposits. The
discharges count public payments, action charges and forfeitures. Returning
a coin to the hidden set is an internal transfer. This statement is for
the listed operations and assumes each lock is covered by the hidden set.

## Reproduce

Run `scripts/check-ledger.sh` with Lean 4.24.0 and the Go version in CI.
To use an existing clone, supply its path as the only argument. The script
extracts the repository's selected node commit into a temporary directory.

[The projector](project.go) checks source file digests, matches the ledger
updates and reads byte offsets, counter routing and amount thresholds
from the node. [The overlay](record_test.go) exercises the node helpers
on a temporary state with real storage, journal and trie commits. It
records words, totals and credits. [The examples](RecordedCases.lean)
compare the model to those observations, including the maximum amount.
The runner also checks that a missing retained debit fails in Lean.

## Scope

The model assumes checked registration, authorization, proofs, accepted
incoming value, exact primitive behavior, separate storage keys, and the
node's snapshot semantics. It tracks retained effects at the boundary
of the ledger helpers. It does not verify the compiler, the entire EVM,
the policy program, the consensus choice of a branch, address balance
overflow outside these helpers or the soundness of a cryptographic proof.
The test calls the helpers directly with synthetic data. It cannot
establish that a network would accept a particular action.

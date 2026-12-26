# Coin and data settlement in the same block

This model starts at the empty public test genesis. A block can contain
signed coin and data deposits, ordinary version 2 coin spends, file
releases and revocations in sequence. The model applies one block reward
after the ordered transactions.

[Supply](MixedSupply.lean) relates public balances, live coin value,
reserves for open files, burned fees and forfeited reserves to scheduled
issuance at every accepted prefix. The incoming counter minus the outgoing
counter is the live coin value plus one reserve per open file. Zero-valued
coin change can remain when the counters are equal.

[Deposits](MixedNonce.lean) share a nonce sequence for each payer.
[Prices](MixedPrice.lean) match the charged amount to the selected
reference price, including repeated prices. The [receipts](MixedReceipts.lean)
preserve the transaction order, cumulative gas and the split between base
burn and producer tip. Closing a file leaves no coin payout or change.
The remainder of its reserve is forfeited.

[Opening correspondence](MixedOpening.lean) starts with verified inputs.
A file closure consumes a parent entry. Its label and marker cannot be
reused after a successful extension. [Branch comparison](MixedBranch.lean)
accounts separately for the value retired on each branch. Earlier spending
on a displaced branch does not enter the replacement branch.

## Replay

Run `scripts/check-protocol.sh --settlement` against the pinned node.
The [Go fixture](record_test.go) compares Pebble and LevelDB for 20 blocks
and 32 database reopens. The branches share four blocks. The first
reaches height eight, the replacement reaches height sixteen. The check
regenerates [the recorded rows](MixedEvents.lean) and requires exact
agreement before checking [both histories](MixedChecks.lean).

Header acceptance and the proof verifier are supplied by the test harness.
The general results assume the stated admission predicates, opening
identities, parent observations and holder set. They cover these monetary
transitions. They do not establish proof validity, consensus selection or
a correspondence for arbitrary node code.

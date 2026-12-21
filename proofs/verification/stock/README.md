# Outstanding coin and data balances

A combined private balance cannot tell us which amounts remain in coins
and which back data. This proof keeps a list of outstanding coin amounts
and a count of live data commitments. It uses the same public and escrow
books, rollback rules and block rewards as the [supply equation](../chain/README.md).

For a retained history described below, `fullValue` in
[Outstanding.lean](Outstanding.lean) proves this equality in wei.

```text
public balances + sum of outstanding coins + live data items × 250000000000000000
  + remaining escrow + retired value = initial public balances + issued rewards
```

The escrow term sums the slots once. Their aggregate word is checked
against that sum. Retired value includes the part of fees that never
returns to a public account, the unused portion of a resolved data
reserve and any value forfeited on closing an escrow.

## What counts as a history

- [Inventory.lean](Inventory.lean) removes one occurrence of the input
  amount. Equal amounts can coexist. Positive change produces one entry.
  A completed data use removes one live item and preserves every coin.
- [Tracking.lean](Tracking.lean) relates the ordinary call journal and
  actual success flags in the model to those inventory changes. It uses
  the existing checked opening and posting conditions. A rejected call
  keeps the inventory.
- [Effects.lean](Effects.lean) also covers direct deposits, payouts,
  policy locks, partial payments, fees, recommits, public transfers and
  discarded effects. A payment or a lock and its fee consume one input.
  The proof derives that the pool can cover both charges. A retained
  action debit can precede a discarded inner call.
- [Outstanding.lean](Outstanding.lean) projects the result back to the
  supply model at every retained height. It proves the private counter
  difference equals the two private terms, bounds an individual coin
  and the live item count, and compares equal-height branches including
  their separate losses. The initial books have zero private funds and
  zero escrow. Public holders are distinct and cover every participant
  in the postings. Their initial sum is below 2^255.

## Executable checks

[Two branches](Forks.lean) use the state and reward observations in the
supply check. Both start with a 1000 wei coin and one live data reserve.
After paying 125, one branch retires 7, credits 8 and recommits 860.
The other discards that settlement and closes the remaining 875.
The kernel rules out keeping the extra coin on the second branch.

Run `bash scripts/check-ledger.sh` from the repository root.
[The recorder](record_test.go) starts with a coin and two data commits
in the selected node. It executes a direct payment, a bundled payment
or a policy lock from the same snapshot, followed by a release and a
revocation. [The examples](StockExamples.lean) check both counters,
escrow and changes to two public balances at all 13 observations,
including all three rollbacks. Account labels in this comparison stand
for the payee and miner. These are isolated transaction postings without
a new block reward. The check rejects eight intentionally wrong claims.

## Assumptions

An accepted opening must refer to an outstanding entry of the right
amount or to a live document. That correspondence is an input to this
proof. The amount list cannot distinguish two secrets carrying the same
amount. See the [single-use checks](../mixed/README.md) for the separate
marker rules. The proof assumes the stated fee splits, balance bounds,
authorized calls and selection of retained effects. It does not prove
proof-system soundness, finality or a translation of all node code.
The recorder uses the test consensus engine and a test verifier to
exercise real state transitions. The selected source digests and recorded
values must be reviewed when their implementations change.

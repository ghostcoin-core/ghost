# Can a recorded marker be left out of the ordered index?

A node charges a direct slot and inserts the same key in an authenticated
index. A holder can use the gap between neighboring entries to prove
absence. A gap must never hide a charged key. This check runs offline.
It introduces no traversal in a wallet or in block processing.

## Result for every modeled insertion history

The existing [index agreement](../Index.lean) gives exact presence and
absence for positive 256-bit keys. It also makes the predecessor unique.
The additional result follows the two successor fields through every
insertion, including before the first key and beyond the last key.

- [IndexKeys](IndexKeys.lean) and [LinkInsert](LinkInsert.lean) prove
  that an old entry keeps its position and extra field. Each nonzero key
  has just one position. A successor names an actual stored key at the
  given position. Its key is larger unless the link closes at zero.
- [StrictWalk](StrictWalk.lean) and [Reachable](Reachable.lean) follow
  positions starting at the zero sentinel. If a larger recorded key
  remains, the next key must advance toward it without passing it.
  Induction on the remaining key difference proves reachability.
  Induction on the remaining key space proves termination. The direct
  slot is occupied exactly when this walk can reach the positive key.
- [FullTraversal](FullTraversal.lean) proves that there is one last
  record. Every record splits the same complete traversal into a prefix
  and a suffix. From a fixed start, step count determines the record,
  and conversely every record has a unique rank. Rank order agrees with
  numerical key order. The closing link returns to the sentinel.
  An empty index has zero advancing steps and one closing link.

## From the selected node to Lean

Run both `scripts/check-ledger.sh` and
`scripts/check-spend-once.sh --openings` in the
[verification environment](../openings.md).

The ledger check runs [a Go test](record_test.go) as an overlay on
the selected node. It inserts the same ten keys in both sets, including
adjacent byte and word boundaries and the largest positive key. It checks
every key, successor, index and output reference against an independent
sort and checks the direct slots. It also compares earlier rows after
rollback, roots after replay and rows after refused duplicates. It checks
absence witnesses before and after inserting the key, and membership
witnesses for the coin entries. The output must equal [LinkRows](LinkRows.lean)
byte for byte.

The opening check builds the projected node transition and
[compares every row](MarkerProjection.lean) before accepting a step.
[MarkerTrace](MarkerTrace.lean) proves that a successful comparison
admits a corresponding indexed history with a direct slot store.
[LinkCases](LinkCases.lean) checks the full traversal theorem for all
22 saved states, including both empty states. Seven intentionally false
claims must fail.

## Assumptions

The general result starts with the zero sentinel, a fresh destination
for every insertion, a key in the supplied gap, a successful direct
charge and no unrelated change to direct occupancy. The two updated
records come from the projected insertion. The tests exercise the real
search and storage paths on finite examples. They cannot prove that all
database states, search implementations or interruptions meet those
premises. Authenticating a root, cryptographic binding, persistent
storage and the correctness of the underlying execution are separate
obligations. The termination proof gives no lookup time estimate.

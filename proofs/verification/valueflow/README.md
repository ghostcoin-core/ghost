# Ordered monetary effects

A balance write can happen before or after a counter update. A successful
escrow action can survive the failure of an inner call. The order and the
snapshot chosen for rollback both matter. This package follows the same
list of operations through the account journal and the three stored
counters.

## Statements

- [ValueMachine](ValueMachine.lean) and [ValueProjection](ValueProjection.lean)
  connect checked arithmetic on natural numbers to the journal and the
  word operations. Every successful checked program has a matching
  execution, including the states at an arbitrary split in the list.
  Unchecked account writes alone do not establish that amounts fit.
- [ValueAgreements](ValueAgreements.lean) checks the operands and ordering
  in the generated routes. [ValueBlock](ValueBlock.lean) shows that one
  release of the output plus fee with two credits has the same effect as
  the accounting split. The recipient can also receive the block tip.
  [ValueCall](ValueCall.lean) connects plain account execution, gas and
  receipt observations to this projection.
- [ValueChain](ValueChain.lean) covers finite admitted histories with one
  reward at each consecutive height. For the zero-balance test genesis,
  `totalSupply` in [ValueReadback](ValueReadback.lean) gives the equation

  ```text
  public balances + hidden value + escrow still held + retired value
    = cumulative issuance
  ```

  Hidden value is read from the cumulative input and output words. The
  held amount agrees with the sum of the live slot balances. Retirement
  is accumulated from the history. Any distinct list covering the paid
  and debited addresses gives the same public sum.
- [ValueJournal](ValueJournal.lean) connects the saved revision and
  account entries to the balance view after rollback. The counter store
  models a snapshot as an immutable value. Reverting can leave auxiliary
  journal data and the next revision number changed.
- [ValueRetained](ValueRetained.lean) joins the recorded operations that
  survive rollback to a concrete five-block history. The final read
  matches the retained execution. The retired amount is 536 units, from
  three burns of 7 and one forfeiture of 515.

## Source and replay

Run `scripts/check-ledger.sh --accounts /path/to/ghost-node` from the
repository root. The script checks the pinned revision and uses objects
from the account and counter suites in the same temporary directory.
The separate `project.py NODE WORK` and `check.py WORK` commands also
work with an exported node source tree and a fresh work directory.

The projector reads 18 Go functions in eight pinned files. It follows
selected calls and verifies their receivers, arguments, frame order and
failure guards. It translates 33 edited routes whose corresponding
equalities must fail in Lean. Another 44 structural edits must fail
extraction. The checker also rejects 48 false arithmetic, order and
rollback claims. It checks the theorem inventory and allowed axioms.

The Go overlay records balance operands and raw counter deltas, then
reads balances and totals before and after the rollback decision for
each of 17 groups. Four groups are undone, then retried. The test
compares the copied state root and log count on rollback and closes
and reopens a temporary Pebble database at each of five heights.

## Scope

The branch theorem assumes admission, fee splits, successful storage
observations, a covering set of accounts and the absence of additional
unmodeled balance changes. The plain successful account call restricts
additional journal operations to refund changes. The trace uses synthetic
inputs at the monetary helpers and the node reward function. It does
not generate blocks or verify signatures, proof soundness, consensus
selection or the implementation of the database. The trace is a finite
comparison. Go parsing, route selection and the compiler remain outside
the Lean kernel.

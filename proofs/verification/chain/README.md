# Issuance and retained balances

At any height of either published schedule, for the retained branch in
`Blocks.lean`, Lean checks the following equation in natural numbers.

```text
sum of public balances
  + (incoming private value − outgoing private value)
  + sum of remaining escrow balances
  + retired fees and forfeitures
  = starting public balances + sum of scheduled rewards after genesis
```

`retainedEquation` also establishes that the private balance never goes
negative and that the escrow counter equals the sum over distinct slots.
`noExcess` and `oneBalance` bound the amounts by the starting value plus
issuance, even if one account receives every reward. The uint256 result
uses a starting total below 2^255 and heights below 2^64.
`sameHeight` compares any two retained histories from the same opening
balances and schedule. They can have different circulating amounts, but
those differences must be accounted for by retirements.

## Scope

* The account list has no repeats and covers the balances being counted,
  including all participants in the postings. It can include initially
  empty accounts. The initial private and escrow counters are zero.
* `Move.ordinary` uses the [ordinary call proof](../funds.md), including
  the checked calls and the funding and coverage conditions for the
  retained operations. `Move.lock`, `Move.slot` and `Move.fee` cover
  creating an escrow, spending its balance and charging a separate
  private fee. Closing a funded slot retires its remainder. A recommit
  returns its value to the private counter. Tips go to a listed account.
  Public transfers and charges can share the same sender and recipient.
* Moves describe retained postings. An outer rollback discards its
  postings. An inner revert may leave a previous action debit in place.
  An orphaned suffix does not contribute to its replacement branch.
  Each retained block ends with one [scheduled reward](../emission/README.md).
* This proof takes the transition order, transaction admission, fee
  split, word checks on the running deposit counter, and completeness
  of the modeled postings as hypotheses. It does not show that every
  node execution or arbitrary contract follows this model. It implies
  neither valid ownership nor soundness of a proof verifier. The private
  counters pool coin and data value. The equation does not enumerate
  unspent leaves or prove every opening is recoverable.

## Reproduce

Run `bash scripts/check-ledger.sh /path/to/ghost-node` from the repository
root with the pinned node commit available. The script checks the
selected Go statements, prepares a temporary overlay, and runs a real
in-memory state database through a coin deposit, a data deposit, two
rewards and alternative escrow outcomes. It compares the seven recorded
quantities at nine points, including both rollback levels and a reload.
The action fee used in the test is synthetic. The example calls the
state functions directly and does not submit transactions.

`NodeRows.lean` compares these rows and `Examples.lean` constructs both
branches using the same rules as the general result. The difference of
868 is the difference between retiring 875 on close and 7 in a fee.
The checker also requires Lean to reject a refund of the retired fee
and a second credit for a locked balance. Source and observation checks
help catch drift. They are not a proof of Go or database equivalence.

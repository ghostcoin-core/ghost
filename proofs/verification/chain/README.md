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

## Public test genesis

[GenesisSupply.lean](GenesisSupply.lean) specializes the equation to
the public test network. The Go check pins the genesis constructor,
commits it to an empty in-memory database and reads back the canonical
block and state. It requires the expected hash, empty accounts and
transactions, and agreement on all seven Ghost header fields. The
projection accepts only the empty allocation. Lean checks the recorded
hash, counters and reward parameters and proves for every covered branch
that circulation plus retirements equals scheduled issuance. A successful
first block witnesses that the empty starting state admits an extension.

This assumes the Go projection, database semantics, and the match between
retained postings and execution. It says nothing about who runs the
network or the genesis of a future launch.

## Launch candidate

[LaunchRule.lean](LaunchRule.lean) models the earliest crossing on a
branch ordered from oldest to newest. It requires a known previous
median and five successors. It proves that changing successors while
retaining the crossing and sufficient depth preserves the selection.
Every tip of greatest work must agree. A tie with one unconfirmed tip
cannot produce a selection.

[LaunchSteps.lean](LaunchSteps.lean) checks two details of the node's
selection. The median is known after eleven timestamps. It reaches a
threshold exactly when at least six of the latest eleven timestamps reach
it, including equal timestamps. The single pass over cumulative work
retains exactly the greatest-work branches in input order. Reordering
the tips or adding a branch with strictly less work cannot change the
selected block or resolve a disagreement. Confirmation counts reported
from the first tied tip can differ.

[LaunchSupply.lean](LaunchSupply.lean) connects this rule to the node's
historical Bitcoin fixture. The Go projection calculates the eleven-header
medians separately, compares the complete reference block, commits it to an
empty database and reads the state back. Lean recomputes the median
conditions for all twenty prefixes. For each of the ten known medians it
checks the second before, at and after the crossing with ten to twenty
headers available. The node and the model agree on 30 successful selections
across four distinct heights and 300 refusals. This historical fixture
has one branch. For the published example Lean checks the selected height,
hash, median, timestamp, confirmation depth, zero allocation and scheduled
issuance under the same retained-branch assumptions as above. The current
source has no scheduled launch. Changing that time requires a fresh review.

The public launch model checks that both the frozen source and announcement
precede the cutoff while the anchor is still unknown. Its successful path
preserves the same selection for every participant. The Go projection pins
the command to the node's cutoff and header reader. Actual publication
times and whether the block was known are external observations. They do
not change block validity.

The checks assume validated Bitcoin headers, correct chain work, a faithful
projection and state semantics. They do not establish the real best chain,
operator independence, public notice, participation or a future launch.
The deployment claims remain outside the formal coverage count.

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

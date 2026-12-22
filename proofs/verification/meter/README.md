# Can the frozen Guard finish the call?

The [program check](../guard/README.md) follows the release and
cancellation decisions. This check adds the actual gas cost of each
instruction on their successful paths. It uses a 250,000 gas call in
both cases. That is the action allowance. Release is a separate call
whose sender may choose another budget.

| Path | Steps | Native charge | Minimum to start | Gas forwarded to last call | Final gas |
| --- | ---: | ---: | ---: | ---: | ---: |
| Release | 96 | 56,000 | 76,869 | 226,425 | 174,003 |
| Cancel | 109 | 31,000 | 35,154 | 242,489 | 215,322 |

Gas returned by a native can pay for later instructions. It cannot be
used to meet that same call's forwarding limit. For example, cancellation
spends 34,678 in total but needs 35,154 at entry.

## What a price change would permit

For the recorded cancellation path [the theorem](MaxRate.lean) derives
the exact range of possible charges. An isolated test with a 238,256
charge leaves 8,066 gas. There is room for a further 4,233 in the
forwarded amount. At the largest compatible charge, 242,489, the
outer frame finishes with 3,833 left. The test executes both rates.
**The network charge remains 31,000.**

The earlier estimate combines the current fee, the ordinary append
allowance and three logs with five topics and 532 data bytes. A second
comparison [uses the changed words](Reserve.lean) of the encoded slot
and the total escrow word. It reserves the ordinary deposit allowance
for the shared append, total-in update and deposit log. It then counts
input bytes, call overhead, a second balance read and the additional
slot events. It charges 2,100 for an unchanged word, 5,000 for a
populated word that changes and 20,000 for a new word.

For a valid open slot with a positive opening time and adequate backing,
the upper bounds in this model are 236,029 for a partial return and
251,910 for a complete one. A zero opening time could leave the
recommitted amount in a previously empty word. Without the positive
time assumption this comparison cannot rule out a higher cost.
The closing bound exceeds what Guard can forward today.

A separate test uses 253,000, increases the call allowance to 265,000
and raises the total gas by 15,000. Guard forwards 257,255 and finishes
with 8,322. The fee check matters even when the bytecode can finish.
At the same base fee, a previously sufficient debit covers that change
exactly when its original tip covers 15,000 times the base fee. With a
different base fee, the maximum affordable price is the signed debit
divided by 23,326,536, rounded down. This assumes unchanged slot and
proof inputs. It does not promise inclusion, continued validity through
expiry, or compatibility with every other frozen policy.
For example, once the base fee is at least seven, the checked fee
rule keeps it at or above seven even through a series of empty blocks.
A debit covering exactly the old minimum at seven cannot be reused
under the larger schedule. Waiting for a cheaper block cannot fix
that case.

For a 30 million gas block the trial permits at most 118 returns before
refunds, or 27 with an action, counting the action's inner return once.
Allowing account refunds up to one fifth of gross gas raises these bounds
to 148 and 33. This assumes every ordinary return is charged inside its
gross gas and the full action fee stays charged. Other transaction costs
reduce available capacity. These are arithmetic limits under stated
assumptions. They do not predict throughput or disk space.

An alternative comparison leaves the original action budget intact.
A positive debit leaving funds, followed immediately by a complete
return of that same slot, changes the same three words twice. Those
words hold the nonce and status, the remaining balance, and the escrow
total. The proof checks this overlap through the slot encoding. If
each repeated change costs at most 1,030, the adjusted closing bound
fits 240,000 and Guard finishes with 6,322 left. Above 1,859 per
repeated change no charge covering that adjusted bound fits the
original call. These are break-even costs. The test does not select
a new price or establish the marginal cost of those writes.

## Keeping existing approvals usable

The [storage check](storage_test.go) measures 2,200 for each of those
repeated writes when the native debit leaves the word cold. The 240,000
case cannot cover that cost. Counting the entire call data and allowing a
cold balance reread and account access raises the complete return
comparison to 258,842. This assumes the same backing and positive opening
time as above. It is a comparison with storage, log and deposit gas.
It does not measure total execution time.

A separate [approval check](authorization_test.go) signs complete and
partial returns once. Both work with the current 31,000 charge. A trial
260,000 charge for ordinary returns leaves the same signed limits too
small. The test policy returns normally even if its inner call fails.
The check inspects the escrow balances, new commitment and logs as well
as the outer receipt. Increasing the ordinary charge alone would break
these approvals.

[An alternative](Refunds.lean) leaves both the signed amount and the
sender's actual refund unchanged. For each account transaction, count
every fully charged return, including work later reverted. Subtract
31,000 per return from gross gas to get the other work. Reserve 260,000
per return plus that other work, less the smaller of the actual refund
and one fifth of the other work. Under that refund rule the additional
space compared with the net receipt is between 229,000 and 235,200 per
return. Transactions without such calls keep their existing net weight.

[Policy actions](Capacity.lean) have a separate allowance of 25,238,536.
This covers the original action gas, a larger debit reserve and up to
eight fully charged inner returns. Do not count those inner returns again
as ordinary calls. A 30 million budget then allows at most 115 returns
including inner calls, or 26 alongside one action. A single account
transaction with gas limit below 3,596,000 fits by itself under the
stated assumptions. A limit below 589,000 fits alongside one action.
These sufficient bounds say nothing about expiry, ordering or fee
eligibility. Larger transactions require an actual work count and may
not fit at all.

The [refund test](refund_test.go) uses the node's refund step with
controlled counter values. It checks the credit to the payer and the
gas pool and compares the capacity calculation with Lean. These checks
do not install a block selection rule, change transaction fees or
establish compatibility for every policy.

## Refunds in a signed payment block

The [execution test](selection_test.go) runs ordinary calls that clear
bookkeeping entries before forwarding the payment to the same registered
policy. It measures gross gas, the refund counter and paid gas during
both assembly and import. The node checks the signatures, balances, slot
state, new commitments and receipts. The proof comparison uses the
measured values for each transaction separately.

In a group of 83 full and partial returns, each caller clears seven
entries. Counting paid gas plus 229,000 per return gives 29,842,956.
Keeping the measured refunds for the callers while protecting the full
return allowance requires 30,357,556. Against a 30 million limit, the
first 82 fit. Replaying the same signed bytes with the last payment in
the next block preserves the measured gas and the returns. A different
base fee can still change the actual amount paid.

[Selection](Selection.lean) proves that for a fixed ordered list of valid
measurements, a running check accepts the longest prefix allowed by the
signed gas limits and the sum of the gross reservations after permitted
credits. It assumes the measured execution and the original gas pool
rules. It proves neither that changing the order preserves execution nor
that delaying a transaction preserves its eligibility. This comparison
does not change transaction selection or the network rules.

## A single signature covering many returns

The [batch test](indivisible_test.go) places one 68,172-byte signed call
between two ordinary transfers. It returns 56 slots in full and 55 in
part. The same bytes execute on two histories from the same test genesis.
In one history another account first clears two of the contract's 84
bookkeeping entries. Each history runs in one block and again with a
separate block for the batch. The test decodes the blocks again before
import to discard cached senders. Assembly and import agree on gas,
refunds and charged calls. The check also verifies the signed bytes,
fees, balances, slots and ordered commitments.

| Earlier clears | Gross gas | Refund | Paid gas | Paid plus 229,000 per return | Protected work |
| --- | ---: | ---: | ---: | ---: | ---: |
| None | 4,870,853 | 403,200 | 4,467,653 | 29,886,653 | 30,003,883 |
| Two | 4,865,253 | 393,600 | 4,471,653 | 29,890,653 | 29,999,403 |

These figures cover the batch alone. Both executions succeed under the
current rules. With the proposed 30 million allowance, the first exceeds
an empty block by 3,883. The second fits with 597 left, although its
receipt shows more gas paid. A limit of 115 returns per block would
therefore be insufficient as an admission test.

[The regrouping theorem](Selection.lean) shows that a fixed list of
valid measurements can be split into ordered blocks exactly when each
whole payment fits both budgets by itself. Delaying the first batch
cannot help if its measured work stays the same. A different starting
state requires new measurements. This test contract is a fixture and
does not establish the prevalence of such batches on any network.

## The largest uniform reservation

A separate signed call returns 112 slots in full. It clears no bookkeeping
entries and receives no refund. The same 68,752 bytes succeed in a mixed
block and alone under the current rules. Of the 4,489,629 gas used,
1,017,629 remains after subtracting the native charges. At 260,000 per
return the projected work is 30,137,629.

[The uniform reservation proof](Selection.lean) covers any measured
account transaction with at least one return. If the other work alone
exceeds the budget, no reservation fits. Otherwise the largest uniform
reservation is the remaining budget divided by the number of returns,
rounded down. This uses the protected refund calculation.

For the 112 full returns the maximum is 258,771. The earlier storage and
event comparison of 258,842 would require 30,007,933 in total. Lean checks
that every uniform reservation at least that large excludes this signed
call at 30 million. The comparison is a conservative model. It does not
establish an empirical minimum cost or a recommended fee.

## How the check works

Run `bash scripts/check-ledger.sh`. The [VM test](record_test.go)
compares the entire trace over eight cancellation amounts and nine
release amounts. It exercises both minimum entry budgets. Three Go test overlays
change only the final native charge. A fourth records the full trace with
the larger allowance and action cost and compares the same instruction
path and forwarding rule. Each runs the storage and log boundary test.
The [projection](project.py) leaves the selected node tree untouched.

[The trace check](ActualCalls.lean) walks the 348 runtime bytes on each
successful route and checks program counters, costs, native calls,
forwarding and remaining balances against the logged rows. For any list
of such charges, [the execution proof](CostTrace.lean) establishes a
necessary and sufficient starting budget and exact conservation of gas,
including gas returned by the child. The [forwarding calculation](Forward.lean)
checks the one-sixty-fourth rule and 64-bit limits.

The trace check concerns gas inside the call. It assumes the measured instruction
prices, memory expansion, access pattern, successful state transitions
and the same control flow. It does not verify the VM itself or the
transaction's total fees. A different runtime or gas schedule requires
new measurements.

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

This concerns gas inside the call. It assumes the measured instruction
prices, memory expansion, access pattern, successful state transitions
and the same control flow. It does not verify the VM itself or the
transaction's total fees. A different runtime or gas schedule requires
new measurements.

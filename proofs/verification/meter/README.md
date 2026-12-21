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

The estimate combines the current fee, the ordinary append allowance
and the cost of three logs with five topics and 532 data bytes. Fitting
the Guard budget does not establish an adequate price for state writes
across a full block.

## How the check works

Run `bash scripts/check-ledger.sh`. The [VM test](record_test.go)
compares the entire trace over eight cancellation amounts and nine
release amounts. It exercises both minimum entry budgets. Two isolated
Go overlays change only the final native charge for the comparison.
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

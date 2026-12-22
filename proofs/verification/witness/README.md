# What a public payment check establishes

A checked payment on the public test network has different requirements
for display and for reuse. The app can show the first block that contains
it. The separate depth test requires two further blocks. A later change
of branch can still remove the first block.

## Fresh work

[The projection](project.mjs) runs the browser's `checkTipWork` with
ordinary and boundary timestamps and work totals above the exact range
of JavaScript numbers. It reads the network, checkpoint, timing, display,
work, origin and seed constants from the implementation. It also compares
the key selection at twelve heights, up to the maximum safe integer.

`accept` proves an exact characterization of the modeled signed BigInt
test. Both the checkpoint and the head must be at most 30 seconds ahead
of the local clock. The checkpoint may be at most 30,720 seconds old and
the head at most 600 seconds old. Write D for the checkpoint difficulty
and E for the clock minus the checkpoint timestamp, in seconds.

```text
periods = floor(max(0, E - 30) / 30)
required additional work = max(1, ceil(periods × D / 4))
```

The stored work up to the checkpoint contributes nothing to that minimum.
`shiftWork` checks this for any common increment. `rising` and
`cannotRecover` show what happens if the same information sits on screen
as time advances. Once a previously accepted view expires, waiting
longer cannot restore it. A new check needs current evidence.

## Two public readings

Each source must give a checked head on the expected network. A source
one behind may be read once more. For a head at the requested height the
hash must match. At one above, the parent must match. At two above, a
checked intermediate header must link both ends. Other heights fail.
`followExact` checks all these cases and `disagreement` rules out
acceptance on conflicting answers. With at least one faithful reading,
`faithful` gives agreement with that reading at the selected height.

`showChecked` models the checks around a completed public transaction
check with a fixed worker view and a nondecreasing clock. `bothTimes`
requires agreement and enough work before and after the evidence check.
`staleDuringCheck` excludes an expired final result. `retired` uses
[the branch proof](../best/README.md) to show why a displaced transaction
needs new evidence. `depthForUse` gives the separate depth calculation.
These results describe a decision when the checks run. They give no
guarantee that an idle page has already noticed a new branch.

## Overlapping observations

`ConsistentHeads.lean` strengthens the earlier predicate without changing
the previous results. Once the source checks pass, `exactExtension` relates
the observed head and its checked intermediate parent to the list of
identifiers above the selected tip. `checkedOverlap` requires equality at
every shared offset in both readings. Each observed timestamp increases
strictly along its path and remains within the clock allowance. The new
limit is 330 seconds from the selected tip and 30 seconds per reading.
`provisionalBound` counts only the worker's selected branch even when both
sources report later headers. The depth used for spending remains separate.

The projection exercises the browser function directly on twenty pairs
of synthetic paths and clock readings. Negative checks include disagreement
before and after payment verification, an expired tip and a delayed read.
The model assumes unique header identifiers, their checked timestamps
and the earlier network and parent checks. It does not model the user
interface, clock accuracy or independent control of a service.

## History and trust

The accepted path includes at most 1,024 headers after the checkpoint.
`exactPinKeys` connects the compact list of at most three earlier seed
heights to the branch's own ancestor lookup. This includes genesis as a
network check. These bounds cover the current header policy. They exclude
the older full key-list compatibility format, competing branches, the
publisher's validation work, restore scans and transaction evidence.

The worker must check the chain and select its best tip. The model relies
on the right network, an authentic checkpoint, correct header and hash
checks, accurate time, and a successful transaction and state check for
the named block. It treats the result of that last check as an input.
See also [the receipt inclusion proof](../inclusion.md). Two origins
can share an operator. Neither source is assumed honest merely because
the origins differ. No proof of finality follows from these tests.

The Lean model is written by hand. Exact source digests require rechecking
the mapping when the selected files change. The kernel compares its answers
with the actual JavaScript arithmetic and key list. The public network
test separately exercises the flow with recorded headers, local endpoints
and the real browser worker. It checks successful leads of one and two,
including the requested parent, and refusal at three.

With Lean 4.24.0, Node 24 and the normal ledger prerequisites, run

```sh
scripts/check-ledger.sh
node --test webapp/test/public-testnet.test.mjs
```

## Checking headers during key backup

[PreparedHeaders](PreparedHeaders.lean) treats only headers that the
worker actually admitted as events. For the same ordered admissions,
stopping after any prefix, or dropping the preparation and starting
again, gives exactly the same branch selection as foreground replay.
A later event may replace that branch. The projection reads the 64-header
limit from the page. The calculation reserves at least one position in
the checkpoint window for the new transaction.

A successful modeled check leaves the fresh pair of readings in
agreement with the selected tip. That tip covers all admitted work.
The observation interval, age and work limits apply when checking
the transaction, regardless of how long the user spent saving the key.
[Executable cases](PrepareCases.lean) and rejected variants cover the
size limit, cancellation, a full window, conflicting current heads,
source independence by origin, an old observation and expired work.

This result assumes a valid local worker store and matching ordered
inputs. It makes no equivalence claim for a different order of arrivals,
a different view of the chain or different clocks. The browser tests
exercise interruption and asynchronous cancellation. Different origins
do not establish independent operators.

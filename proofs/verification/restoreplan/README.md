# Native restore requests

[The Rust planner](../../../client/src/restore_requests.rs) asks a
`LookupSource` for hints, a note, leaves and related records. This package
checks that planner from the first tag through a completed walk. It is
separate from [authenticated index reads](../lookup/README.md) and
[processing the returned chain history](../coinrecovery/README.md).

## What was proved

[PlanSearch](PlanSearch.lean) follows the two loops. It probes zero,
doubles from one through 1,024, then halves the bracket after the first
miss. The largest possible bracket spans 512 numbers. Nine halvings
suffice, so the search needs at most **21 real probes**. This bound,
the remaining padding slot and [the bound on the returned number](PlanBounds.lean)
hold even when replies change from one slot to another. The termination
proof checks that the finite Lean recursions reach the Rust exit conditions.

[PlanCoverage](PlanCoverage.lean) gives the completeness condition.
For every probe slot and every number from 0 through 1,024, assume
that an eligible hint exists exactly when that number is below `count`.
Then an empty history gives `Nothing`. Counts from 1 through 1,024
return the last number and an observed position. Larger counts give
`BeyondLimit`. Gaps can arise after exclusions or from incomplete
replies. No completeness conclusion applies then.

[PlanSelect](PlanSelect.lean) checks the first lowest position with the
requested tag outside the list of skipped pairs. It checks the largest
strict predecessor for a missing key and the preference for an exact
marker hit. Tied maxima use the last occurrence. [PlanSend](PlanSend.lean)
ties the selected position to a hint in the actual reply. It also checks
the public bucket arithmetic and bounds on a completed padding draw.

[PlanSchedule](PlanSchedule.lean) verifies exactly 31 requests per
completed session. Every slot fits a byte and its database and kind match
the source plan. The recorded reply belongs to the exact request at that
slot. [PlanResult](PlanResult.lean) checks the following addresses.

| Slots | Requests | Record source |
| --- | --- | --- |
| 0–21 | Lookup hints | Active tag buckets, then padding |
| 22–24 | Note, coin leaves, coin page | Selected position, position divided by 64, position divided by 4,096 |
| 25–27 | Marker hint, marker leaves, marker page | Opened note’s marker, then marker position or its predecessor |
| 28–29 | Lookup leaves and page | Predecessor of the first tag when the search found nothing |
| 30 | Overflow | First tag bucket in the overflow table |

Where the relevant input is absent, the corresponding requests use
padding. Even `BeyondLimit` still queries the first tag's overflow
bucket. An empty database gives index zero. The implementation forwards
real positions from hints without checking them against the advertised
table lengths. A selected address need not be an existing record.

[PlanRead](PlanRead.lean) requires a 380-byte note, the correct offset in
the minipage, a successful opening and the requested coin number and type.
Only the designated authentication error permits the short-note fallback.
A marker query can use a matching opened note. Accepting the coin also
requires the reconstructed commitment to equal the fetched leaf.

[PlanWalk](PlanWalk.lean) checks the ordered prefix of exclusions on
every retry and proves that skipped pairs are unique. Each completed
walk runs between one and `max(limit, 1)` sessions. The default of 16
permits at most 496 requests. Every nonfinal session failed the candidate
check. If every session added a skipped pair, the budget was exhausted
and no note was verified. [PlanOrigin](PlanOrigin.lean) traces a verified
result to the last session, an eligible hint from its actual probe and
the matching note and leaf replies.

## Reproduction

From the repository root with the repository's Rust and Lean toolchains
and locked parser dependencies available, use a fresh output directory.

```sh
work="$(mktemp -d)"
python3 -B proofs/verification/restoreplan/project.py "$work/restore"
python3 -B proofs/verification/restoreplan/check.py "$work/restore"
```

[The projector](project.py) pins the complete planner and the imported
wire widths. [The extractor](extract.rs) parses Rust with the project's
locked `syn` version. It translates constants, database mappings, comparison
operators, search arithmetic, the session floor and all nine follow-up
calls. It checks the surrounding control flow, sender, reply access, note
checks and retry order against supported Rust syntax.

[The offline driver](driver.rs) compiles the unchanged planner with
deterministic observations. It checks all 1,026 contiguous counts from 0
through 1,025, comparing the expected outcome and tracking the peak
active probe count. It checks query order, record and reply identity,
random input labels and padding draws, including a rejected draw.
[PlanReplay](PlanReplay.lean) and [PlanExamples](PlanExamples.lean)
compare the fixed plan, aggregate sweep result, 32 complete session
traces and 12 walks against Lean. Record numbers and padding flags have
an injective encoding. [The checker](check.py) requires the 83 named
results, rejection of 23 false claims, disagreement on eight modified
Rust decisions and rejection of six changed source structures.

## Boundaries

The translation and staging code, standard Rust integer and collection
semantics, and correct execution of the toolchains are trusted. Tags and
markers are represented as fixed-width big-endian integers. Note, leaf
and randomness tokens stand for the corresponding observations. All
key-dependent operations, authentication, reconstruction and random
inputs are external. A given note and leaf return the same opening result
within a session. The tag used for a number in a session is also used
when recording its exclusion. No keys are used in the offline checks.

A completed run assumes allocations succeed, callbacks return and rejection sampling
eventually receives an accepted draw. The request bound covers fetches only.
It places no bound on random draws or elapsed time. These results do
not authenticate the server or its hints, verify witnesses or settlement,
or establish a privacy property.

# Canonical tree history

When a node changes branches, the history used by a private restore must
follow the new branch. A reader reopening after an interrupted update
must know which blocks are committed.

## Kernel results

[Movement](Movement.lean) proves `matchesRebuild` for a successful logical
move. [Recovery](Recovery.lean) connects that result to the writes. In
`publishedAsFresh`, the committed block sequence and visible head match a
clean replay through the target. In `durablePrefix`, a stop during application
leaves a prefix of that target. Given stable links on the same branch,
`resumeSuffix` starts immediately after the published prefix or rebuilds
from genesis if the head is absent.

- [Fork](Fork.lean) proves that the two cursors find the highest common
  height when the headers are readable and genesis is shared. At equal
  heights with different hashes, the old link is checked first. A missing
  incoming link in this search returns before changing the stored branch.
  Missing old links can require a rebuild. A common identifier fixes the
  earlier prefix under the single-parent assumption.
- [Walk](Walk.lean) proves the hashes selected by descending parent links,
  the endpoint array bounds and the forward height updates. It reuses the
  [quota proof](../quota/HistoryReplay.lean) of the eight-level ordered
  height traversal, including the top of the unsigned 64-bit range.
- [Revert](Revert.lean) proves newest-first removal through the fork and
  the exact old prefix after each successful revert write.
  [Movement](Movement.lean) covers preflight, unchanged tips, direct
  growth with a matching parent, branch changes and full rebuilds.
- [Publish](Publish.lean) distinguishes a missing header from a records
  error. On a records error the last empty run is committed through the
  parent unless its write fails. A header error skips that final flush.
  [Recovery](Recovery.lean) also models the single stale retry and
  invalidation of the head before reset clears other keys.

## Connection to Go

[The projector](project.py) pins the selected node files by digest.
[The extractor](project.go) parses `core/ghosttree/sync.go`, checks the
order of key operations and exits, and emits [the guards and arithmetic](SyncRules.lean).
The rest of the Lean control flow is a hand-written model. Eleven changes
to scratch copies must alter the projection or be rejected. The cursor
proof is recompiled against the changed tie rule and must fail.

[The test overlay](record_test.go) executes the compiled node on a
memory database. It captures callbacks, committed heads, reset, final
head and exit class for 23 cases. Each observed head is also checked
against a separate store built one block at a time by `ApplyBlock`,
including the rollback entries on its ancestry. A rebuild may retain
abandoned block entries. The comparison excludes only those extra block
keys after reset. Eleven walks ending at the maximum height check each
visited header against the constructed parent chain.

[The differential checks](Differential.lean) compare [these observations](Observed.lean)
with [the trial model](Trials.lean) by kernel reduction. The runner checks
50 named history results, checks the reused quota dependency separately,
and requires eight false claims to be rejected.

## Reproduction and limits

With Lean 4.24.0 on the path and `node` pointing to the archive selected
by [NODE_COMMIT](../../../webapp/test/e2e/NODE_COMMIT), run from the
repository root.

```sh
verify=proofs/verification/history
work=$(mktemp -d)
python3 -B "$verify/project.py" "$node" "$work/history"
python3 -B "$verify/check.py" "$work/history"
```

The theorems cover logical block identities and commit boundaries. They
assume stable, checked header links, a valid initial prefix when preflight
succeeds, faithful records, and correct per-block apply and revert effects.
A successful batch must publish its head and contents atomically and keep
them visible on reopen. A failed batch must publish nothing. Reset sweeps
must leave the cleared head and flags untouched. A records error means
an ordinary error distinguishable from the internal stale sentinel.

The proofs do not establish those storage contracts, byte-level record
semantics, arbitrary concurrent behavior, Go compiler correctness, or
recovery from physical disk faults. The compiled checks are finite examples.

# Native data recovery across a branch change

The client saves the selected settled tree and reports spends all the way
to the current tip. After a branch change the same opening may have a
different spend position, a different purpose or no spend. A result is
readable only at the exact tip for which it was computed.

## What is checked

- [DataStream](DataStream.lean) and [DataOpenings](DataOpenings.lean)
  follow decoded data logs through the native sequence and note gates.
  On success, the rows equal an independent scan of the selected tree in
  receipt order. It keeps each marker's first valid opening. A conflicting
  authenticated record defers an error. Rollover through the selection
  clears the prior tree and its errors. Later blocks cannot clear an error
  in the selected tree. The ordered scan composes across saved windows.
- [DataIndex](DataIndex.lean) follows the two vectors, positions map,
  zero sentinel and successor indices in `DataSpends`. For any accepted
  insertion sequence, popping in reverse restores all four structures.
  This includes an interrupted batch that got as far as its first
  rejected marker. The predecessor key is a deterministic observation of
  the positions map. Removing the inserted key restores the same map
  before the second predecessor lookup.
- [DataReplay](DataReplay.lean) and [DataTrial](DataTrial.lean) check
  the linked history, per-block root comparisons, receipt and marker
  error priority, deferred errors and the final root checks. Failure
  retains the old prefix. Success retains the selected boundary, sequence,
  scan and spend index. Only the through-tip index supplies reported
  statuses. An empty refresh can succeed.
- [DataRecord](DataRecord.lean), [DataLifecycle](DataLifecycle.lean)
  and [DataSpends](DataSpends.lean) derive the location assumed by
  [RecoveredStatus](../datareturn/RecoveredStatus.lean). Spend positions
  start at one. A reported purpose comes from the corresponding zero-based
  slot, in bounds below 2^40. From genesis the purpose is reported exactly
  when a successful addressed log with that marker has the data spend
  topic, 21 bytes and matching code 1 for reveal or 2 for revocation.
  An unspent result excludes every spend of the marker in that history.
  When replacing a suffix at the same selection, the status and purpose
  for each returned item are unchanged exactly when the marker has the
  same positions and purposes in the two suffixes. The tip and private
  absence paths are outside this comparison.

## Correspondence and limits

`project.py` stages the production bodies from `client/src/receipts.rs`,
`restore/history.rs`, `restore/paths.rs`, `restore/data.rs`, the two
`restore/data/` entry points and `lookup/data_markers.rs`. The syntax
extractor uses the workspace's locked `syn` dependencies. It translates
12 guards, sizes, codes and index rules. It checks the remaining syntax
against a reviewed digest after replacing just the translated expressions.
Each of 12 changed rules must alter both the generated Lean definition
and a compiled result. Another 16 changes must alter the residual syntax.

The fixture build enables the two test-only RLP encoding helpers.
The staged receipt decoder and recovery path use the production bodies.
The driver builds legacy and typed RLP receipts, including multi-log and
quiet blocks, with synthetic header, note and root observations. It runs
the native receipt reader and recovery code. Lean checks 54 histories,
including 16 successes with 40 returned records and 38 errors. The driver
compares each success with one-shot recovery, accounting for `NoMatch` on
an empty tree result, checks returned paths against tree labels and
rejects stale tip reads. All 22 failed updates of a saved session retry
the old history. Six more examples use a compact frontier at the last
32-bit position to compare rollover behavior directly.

The general proofs start at decoded inputs. Header verification, digest
labels, decryption and reconstructed commitments, path and root outputs,
and the chosen network, fixed key and chain identifier are supplied
observations. The replay equality theorem uses the explicit block binding
of [RefreshHistory](../datareturn/RefreshHistory.lean). The positional
model assumes the native 64-bit target and bounded source fields. Errors
are grouped by kind. A failed trial exposes only the unchanged saved state
and an error. Allocation, panics, cache contents, RLP correctness, sorted
search implementation, witness validity and primitive correctness are
outside the proof. The Rust comparisons are finite. The projection leaves
a manual correspondence between the checked syntax and the higher-level
state machine.

## Reproduce offline

From the repository root, with the locked Rust dependencies cached and
the project's Lean toolchain available, use a fresh temporary directory.

```sh
work=$(mktemp -d)
python3 -B proofs/verification/datarecovery/project.py "$work/check"
python3 -B proofs/verification/datarecovery/check.py "$work/check"
```

The checker compiles the five required `datareturn` modules together in
the work directory and checks their 39 results separately. It checks 87
local results and ten generated comparisons, including all axioms, then
requires the kernel to reject 12 altered rules and 19 false claims.

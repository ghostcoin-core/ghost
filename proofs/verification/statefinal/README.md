# StateDB storage through finalization

This package tracks one ordinary account across transaction and block boundaries.
The storage key and value labels preserve equality and zero. Each slot records
its block-start value, current trie value, origin cache, pending and dirty
writes, staged encoding and first recorded origin. A present nil encoding
(`some 0`) is distinct from a missing map entry (`none`).

## What Lean checks

- `SlotReads`, `SlotBatch` and `SlotFlush` cover cold reads, the dirty,
  pending and origin lookup order, snapshot fallback, no-op suppression,
  chronological logging and reverse replay. A reverted key can remain dirty
  with its prior value. Finalization moves dirty values to pending, and a trie
  update skips a net no-op, deletes a changed zero or stores the new word.
- `StateExecute` and `StateHistory` compare the cache model against a
  specification with one value per key. `everyRead` covers arbitrary finite
  histories of transactions, intermediate roots and successful commits with
  fresh opens. Both getters agree with the specification at each boundary.
  `insertCommit` covers extra intermediate roots and commits with the same
  subsequent transaction inputs.
- `StateOrigin` proves `blockOrigin`.
  Within a block it tracks the original value across account destruction,
  reset and recreation. A complete path-backend deletion pass recovers
  the original for every changed slot. The hash backend skips that pass.
  An aborted pass drops that account's origin map and marks it incomplete.
- `SlotBytes` proves exact short-string RLP decoding and zero padding for
  32-byte words. `flushBytes` connects these results to the projected trie
  action for any fixed-width, zero-preserving representation that maps only
  zero to the all-zero word.
- `StateCalls` checks latest and committed values during a write sequence
  and after an ordinary contract call, including a reverted call.

A transaction slice permits an optional account creation or reset first,
ordered slot writes, other dirties of the live account, then optional
self-destruction. A revert rolls back this entire slice. Account emptiness,
the decision to self-destruct, other surviving dirties and the execution
outcome are inputs. There are no outstanding journal entries at the start of
a slice. History equality covers visible values and account existence.
Deletion hides the removed object's private maps.

## Source and compiled checks

Run from this directory with Go, the node dependencies and Lean 4.24.0
available. `NODE` names the node checkout. `WORK` must be a new directory
under an existing scratch directory.

```sh
GOMAXPROCS=2 python3 -B project.py "$NODE" "$WORK"
python3 -B check.py "$WORK"
```

`project.py` validates 26 source digests. They agree at node revisions
`0f6d4b8ed1185862c95f4212327c1343ea497012` and
`5865a7259d9e6f7690afcf28d0275d2c78d66db6`. `project.go` uses the Go AST
to extract cache order, branch conditions and byte constants. It checks
surrounding data movement and call order against selected Go statements.
It regenerates `SlotRules`, `StateRules` and `ByteRules` from reviewed
templates. The runner compares these and all observation modules byte for
byte, tests 34 isolated Go changes, checks the theorem inventory and
axiom dependencies, and requires rejection of an inverted no-op guard
and 20 false claims.

The first Go overlay uses temporary Pebble databases with hash and path
tries. Direct trie reads, real synchronous snapshots and a forced snapshot
storage error yield identical traces. Each trace spans 16 transactions, six
intermediate roots and four commits followed by database close and reopen.
The fixtures compare four slots, both getters, actual trie contents,
journal prevalues and staging maps. A second account has an unchanged
sentinel. Getter observations use a copy to avoid warming the live caches.
The supplemental `handleDestruction` probe explicitly duplicates the
original's two origin maps before the probe. This isolates metadata
processing from `StateDB.Copy` behavior. The live state performs the real
commit and reopen. Additional fixtures compare the staged bytes and
readback of nine words.

The second overlay runs six signed Ghost account calls through
`applyTransaction`. Its opcode tracer captures 18 SSTOREs, both getters
before each write, the final STOP or REVERT and the returned receipt status.
Two calls revert. The fixture reads the two keys after each transaction and
opens the resulting root in a fresh StateDB.

## Boundaries

The Go-to-Lean mapping and its templates are reviewed translations.
Compiled examples give finite evidence of correspondence. The proofs assume
successful database and trie operations, faithful key binding, correct
snapshot contents or a failed read returning no bytes, and faithful
enumeration when a deletion pass reports completion. The commit rule assumes
the returned root exposes the completed trie image. Failure recovery,
crash durability, concurrency, arbitrary EVM execution, bytecode semantics,
the full trie implementation, snapshot generation, StateDB copying and
cryptographic properties remain outside these proofs.

# Canonical history block entries

The coverage decision uses a block's height and frame length. Restore
iteration and rollback also need its ordered positions. These checks cover
the split between those operations in `core/ghosttree/history.go` and
`core/ghosttree/sync.go`.

Run both commands in this directory for a selected node checkout and a
fresh work directory. The runner recompiles the repository's existing
big-endian definitions and lemmas from `../range` in its own directory.

```sh
python3 -B project.py "$node" "$work/historyframe"
python3 -B check.py "$work/historyframe"
```

## Results

* `exactSize` characterizes the valid lengths as eight bytes plus an
  integral number of 13-byte slots. `slotBounds`, `outputSize` and
  `outputOrder` establish the field bounds, number and order of entries.
  `sameDecode` compares all inputs with the prior append loop. The empty
  slot list preserves Go's nil slice.
* `blockRoundTrip` recovers every list of slots whose fields fit the Go
  types. `reencode` preserves every byte of an accepted input, including
  leading zeros. The kind is a byte. Its semantic validity belongs to
  later operations.
* `sameSlotReport` and `sameCoverage` preserve the logical database reads
  and errors for each caller. `acceptedIff` requires a successful read
  sequence, a complete frame and a matching height. `writtenCoverage`
  ties the encoder to both consumers under the expected canonical head.
  `malformedBeforeNumber` covers the order of those two checks.

The typed Go projection checks eight bodies and emits their widths,
offsets and guards. It rejects 21 altered copies. The compiled tests
compare both paths using a memory store, including read failures and
missing, stale or incomplete records. Lean replays 16 frame observations
and 16 coverage reports. The kernel checks the general statements over
the model. The source digests, Go syntax checks and executions support
the mapping to that model.

The history lock and storage replies are inputs. The canonical lookup
returns the hash supplied by rawdb. The model assumes ordinary Go slice
lengths and allocations that fit the process, stable bytes while read
and standard big-endian semantics. It treats hashes as opaque. Database
implementation, persistence, compiler behavior, resource use and runtime
timings lie outside the proof.

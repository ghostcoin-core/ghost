# Path database history recovery

This package follows a complete retained reverse delta from the node's
five freezer tables through `triestate.Apply`, the path disk layer and
removal of the superseded state IDs. The original account and slot values
are inputs to this package.

## Checked claims

- `historyBack` reconstructs the header and ordered entries after a write
  and read. It covers the version byte, 20-byte addresses, 32-byte roots
  and slot keys, big-endian sizes and offsets, account and storage payloads,
  and each account's slice of the slot index. The index widths are 33 and
  37 bytes. The fixed header is 73 bytes. Empty payloads encode absence.
- `applyDelta` restores the previous account and slot map from the post-state
  and a complete delta. Its result is independent of both Go map iteration
  orders. A previously absent account must exist in the post-state, with
  deletion records for its storage. A previously present account can be
  restored even when it was removed. The storage and final state roots are
  checked against the expected labels.
- `recoverParent` reads the supplied bytes and follows the retained histories
  backwards. `checkedDisk` proves a successful revert decrements the state
  ID and selects the supplied parent. `checkedWalk` bounds the number of
  applied histories. `canRecover` characterizes the chronological metadata
  checks for a known ID. A matching disk head is checked separately at each
  revert. `batchBounds` covers the 10,000-row metadata read limit.
- `closedRecovery` connects the restored state to the ID map after successful
  head truncation. The target retains its ID and the newer roots lose their
  entries. The proof allows reuse of roots other than the target. The target
  ID must denote the nearest retained occurrence, since the loop stops on
  the first matching root.

## Inputs and scope

`Admissible` requires a nonempty account index, strictly increasing account
addresses and strictly increasing slot keys per account. The slot loop uses
an all-zero initial comparison key, so the first slot key must be positive.
An all-zero account address is allowed. The canonical encoding omits empty
per-account storage maps. The decoder ignores the slot offset when the slot
count is zero. `proper` and `within` bound the one-byte sizes, four-byte
cursors and total slot index bytes. The host must fit the allocated slices
and state IDs in its actual integer widths.

`Delta` requires the recorded values to be the actual originals and all
omitted values to be unchanged. `Link` requires valid parent account records,
correct parent and post-state labels, and no incomplete-account markers.
The proofs assume faithful account decoding and encoding, key binding,
successful trie reads, updates, commits, node merges and writes. The root
functions are deterministic parameters. The value restoration argument uses
the supplied delta and makes no inference about data from root equality.

The recovery model starts with normalized roots, a writable path database,
a supported trie loader and the complete requested freezer range. Successful
reads supply the requested contiguous rows. The disk layer, buffer,
freezer and index updates must persist their specified results. I/O failures,
partial writes, crashes, synchronization, trie internals and cryptographic
properties are outside the result. The model makes no claim that an error
after a completed layer undoes that layer.

## Reproduce

Run in this directory with the node's Go toolchain, its dependencies and
Lean 4.24.0. `NODE` is the node checkout and `WORK` names a new directory
under an existing scratch directory.

```sh
GOMAXPROCS=2 python3 -B project.py "$NODE" "$WORK"
python3 -B check.py "$WORK"
```

The runner verifies 15 source digests. The Go AST projector extracts the
wire widths, comparison operators, empty-value guards, batch limit and
range checks. It verifies selected statements and call order surrounding
those expressions. Four reviewed Lean templates and the compiled observation
must match the checked-in modules. The runner also tests 41 isolated changes
to Go source. A change to the account index size must break the corresponding
Lean theorem. Each of 25 false claims must fail at its own source line.

The overlay test commits four states at block numbers 11, 25, 42 and 61
to a temporary Pebble store with a state history freezer. It records three
accounts, two slots per address, and the three complete reverse deltas.
The test closes and reopens the databases, recovers from ID 4 to ID 1,
checks the history head and state ID mappings, then reopens the result.
A separate format fixture includes incomplete-account flags.

Lean compares the exact stored bytes, each intermediate parent image and
the final restored image against these observations in ordinary and reversed
map orders. The finite fixture associates observed roots with their measured
account and storage values. The compiled trace is evidence for this specific
execution. The Go source translation and external storage behavior remain
trust boundaries.

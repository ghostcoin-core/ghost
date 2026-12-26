# Coin recovery from receipts

This package checks how the Rust client turns a selected chain and its receipts into
coin history. It covers `restore_coins_from_receipts`, `begin_coin_recovery` and
`CoinRecovery::refresh` in [coins.rs](../../../client/src/restore/coins.rs).

## What the proofs establish

- `acceptedIff` characterizes success. The session must have the right network and a
  still-settled boundary. The blocks must link from that boundary to the exact selected
  tip and agree with every available selected hash. Header decoding, receipt checks,
  record order and both root checks must pass, including on quiet blocks. A marker
  pointing to two different commitments prevents success. Genesis has its own root
  checks. The range argument reuses [the shared data recovery
  proofs](../datareturn/CheckedRange.lean).
- `openedIff` checks the note type, published salt and commit value when present, and
  the rebuilt commitment. The short encoding is tried only on an unauthentic current
  note with valid padding. `discardedHistory` keeps the tree, position and reason of
  every discarded note in order. `retainedAll` and `noRepeatAuthorities` preserve the
  first matching authority per marker.
- `publicFirst` and `conflictLast` distinguish an early public failure from a private
  conflict reported after all blocks. `sameReadCount` shows that changing only local
  note outcomes cannot change how many blocks are consumed, given the same public state
  and boundary.
- `ownedEvidence` requires the selected network, tip hash and chain identifier, an
  available path, a positive amount, an unspent marker and a suitable settled root. A
  spend through the tip wins even when recent. An earlier tree uses only its final
  root.
- `refreshSaved` identifies the exact retained prefix. `rollbackLeaves` and
  `selectedMarkers` connect the sentinel-inclusive keep count to undoing predecessor
  rewrites in reverse insertion order. On error the saved session is unchanged.
- `fromFullReplay` proves equality of the returned history **and** the next session for
  a successful full scan and a refresh using any settled prefix of those packets.
  `twoScans` proves the converse after two successful calls. It requires that the
  selected hashes still agree with the reused prefix. The replacement suffix may differ
  from the older one.

## Correspondence and limits

[project.py](project.py) pins the Rust inputs and extracts the recovery functions,
sequence and header-link checks, opening logic, tree frontier, marker insertion and
rewind, status and ownership queries, and root selection. [driver.rs](driver.rs)
compiles those routines with synthetic observations. It builds fixture roots by whole
layers, checks every returned path against its root and checks each marker successor
against sorted keys. A second identifier that opens no notes must consume the same
number of blocks. Every refresh is followed by a valid retry compared with a fresh
scan.

Lean decides the emitted results for 51 full scans, 25 refresh trials, 72 root choices
and a rollover using a compressed frontier with `2^32 - 1` leaves. The Rust harness
also checks every permutation of five markers at all six rewind lengths. Five
separately compiled changes must alter the trace. The kernel must reject the false
statements listed in [check.py](check.py).

The universal results concern the Lean model. The source pins and compiled examples
check correspondence on those inputs. The Rust compiler, general Rust semantics and
cryptography are outside the proof. Chain selection, header and receipt decoding,
decryption, commitment recomputation and root equality are observations. The model uses
equality tokens for byte strings, bounded height and position checks, and opening
indices for path availability. The harness uses deterministic tree tokens and a marker
list token in place of digests. It omits the production Merkle cache.

The undo proof assumes a deterministic in-bounds predecessor lookup over the remaining
keys and a sequence of successful insertions. Timing and network privacy are outside
the read-count result.

## Run

Use the repository's Rust and Lean toolchains. From this directory, pass a fresh output
path to both commands.

```sh
work="$(mktemp -d)/coinrecovery"
python3 -B project.py "$work"
python3 -B check.py "$work"
```

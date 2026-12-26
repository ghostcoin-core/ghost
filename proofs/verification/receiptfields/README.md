# Reconstructing receipts from storage

The node stores a status tag or historical post-state root, cumulative
gas and a list of logs. A stored log contains its address, topics and data.
Full receipts also need the block transactions. Their order supplies the
transaction identity, destination, index and fee information.

## What the proofs cover

- [Codec](ReceiptCodec.lean) checks both field orders, including the bloom
  in the consensus layout only. Fresh status decoding accepts an empty tag,
  one byte equal to 1 or a 32-byte root. The typed decoder checks length,
  type, framing and status in that order. Its receipt and index switches
  include types 1–3 and 0x50–0x58. The [transaction gate](../txgate/README.md)
  admits Ghost transactions only through 0x57.
- [Reconstruction](ReceiptRoute.lean) covers the nine Ghost receipt types.
  Account and binding creations select a sender and nonce when the
  destination is absent. Their price is the fee cap with a nil base fee
  and the lesser of the cap and base plus tip otherwise. A missing header
  supplies an explicit zero. Other Ghost types have zero effective price.
- [Positions](ReceiptWalk.lean) proves receipt and event placement for
  arbitrary lists, including empty receipts and repeated payloads. Each
  log carries the block and transaction identity and index. Log indices
  are consecutive and unique when the total fits the 64-bit counter.
- [Readers](ReceiptReaders.lean) proves full readback, missing data and
  length mismatch behavior. Raw log reads skip the status check. On a
  count mismatch, `ReadReceipts` fails and `collectLogs` can still return
  the decoded logs with their metadata unset. [Lookup](ReceiptLookup.lean)
  proves the canonical header and index requirements, first match, and
  the exact event returned from a stored receipt at a chosen position.
- [Gas](ReceiptGas.lean) proves ordered cumulative deltas telescope.
  Given a successful [block gas trace](../blockgas/README.md) from an
  initially full, bounded pool with ready inputs, preserving each type,
  status and cumulative total suffices to recover every charge and the
  total. This includes charges on failed execution.
- [Notifications](ReceiptFeed.lean) connects the reconstructed events to
  [publication](../publication/README.md). For normalized receipts the
  log feeds on a successful switch carry removed events from displaced
  blocks, then live events from the new prefix, each oldest block first.
  The final head's logs are supplied separately by the caller.

## Reproduction

Use Lean 4.24.0 and the node Go toolchain. Set `NODE` to a clean archive
of the [selected node revision](../../../webapp/test/e2e/NODE_COMMIT).
From this directory run

```sh
work=$(mktemp -d)
python3 -B project.py "$NODE" "$work/receiptfields"
python3 -B check.py "$work/receiptfields"
```

[The projector](project.py) checks 27 file digests. [The Go extractor](project.go)
uses the parsed declarations, switches, loops and assignments to generate
[the layout](ReceiptLayout.lean). It checks the order of selected reader
and writer operations. Twenty-one altered sources must change the projection
or fail the corresponding checks. [The checker](check.py) also rebuilds
the changed log counter and requires both position proofs to reject it.
It checks 63 named results, limits their axioms to the project's standard
allowlist, and requires 18 false claims to fail. A standalone build compiles
its imports. The integrated build can reuse the freshly checked `blockgas`
and `publication` outputs in the same temporary parent directory.

[The Go overlay](record_test.go) compares storage, consensus and index
bytes with explicit field lists and exercises real raw database accessors.
[Lean compares](ReceiptCases.lean) the compiled outputs with predictions
for 20 reads, 128 possible typed prefixes in four input classes, index
encoding and ten status tags. Two reads close and reopen a temporary Pebble
database. One mixes synthetic transactions spanning the Ghost codecs.
The other applies four signed account transactions. Two retained logs
surround a reverted log, followed by a contract creation. After reopening,
their positions are (transaction 0, log 0) and (transaction 2, log 1), with
a cumulative charge of 369259 gas.

## Limits

The proofs assume faithful extraction, fresh unaliased objects, 64-bit
node widths, normally returning helpers and a consistent database view.
Missing records and outer framing failures are represented as absent input.
Individual RLP primitives, byte framing, bloom computation, hash identity,
sender selection and address derivation remain external operations. The
compiled checks exercise concrete implementations on finite examples.
The general field proofs cover Ghost transactions and the typed decoder
branch. They exclude legacy envelope decoding, blob accounting, transaction
validity, EVM semantics, crash durability and subscriber delivery.

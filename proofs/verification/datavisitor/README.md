# Native data receipts through recovery

[`endToEnd`](VisitOpenings.lean) starts with the original receipt byte
lists. For any successful refresh from genesis, each reported opening
comes from a successful data commit at or before the selected height.
Its status and spend purpose at the checked tip come from the entire
history through that tip. The first spend position is one. An unspent
report at that tip excludes a reveal or revocation for its marker in
the supplied history.

## What the proof connects

The [receipt reader](../receiptread) proves canonical RLP parsing,
address selection and callback order. The [session proof](../datarecovery)
starts with decoded data events. This package connects them at
[`read_data_block`](../../../client/src/receipts.rs).

- [VisitFields](VisitFields.lean) checks a single-topic 436-byte commit.
  The first 40 bytes carry tree index, position and leaf, followed by
  the exact 380-byte note and 16-byte salt. A spend uses two topics,
  the second being the marker. Its body starts with 1 for reveal or 2
  for revocation, followed by 20 party bytes. This visitor passes just
  the marker and purpose to recovery. `decodeEquals` connects those
  callbacks to `Ghost.DataRecovery.decodeLog`.
- [VisitTrace](VisitTrace.lean) proves that processing calls in order
  with append refusal and a possible malformed suffix gives exactly
  the recovery scan result and ordered spend calls. A refused append
  stops before subsequent callbacks. A malformed suffix leaves any
  earlier spend calls in the trial. [VisitBlock](VisitBlock.lean) checks
  the root before any calls and the priority of receipt errors over
  pending marker errors. `allParsed` derives complete parsing of every
  receipt in a successful refresh, including the suffix beyond the
  selected height. `onError` preserves the saved state on failure.
- [VisitWire](VisitWire.lean) identifies the receipt fields and original
  log index for an accepted data event. The fixed-width numeric names
  for marker bytes are injective. [VisitSpends](VisitSpends.lean)
  derives the spent slot and purpose, including any saved prefix.
  `replaced` compares two successful suffixes with the same selected
  boundary. A saved item's status and purpose stay equal exactly when
  that marker has the same spend positions and purposes in both suffixes.
- [VisitOpenings](VisitOpenings.lean) applies the selected-window scan,
  retaining the first valid opening for each marker in the selected
  tree. `exactOpenings` checks the complete result in order and saved
  index. `openingSource` distinguishes an opening in a saved prefix
  from one supplied by a specific new receipt.

## Native comparisons and assumptions

The [projector](extract.rs) reads the Rust syntax for callback status,
topic patterns, tag and size comparisons, note and salt reads, purpose
byte and code dispatch. [project.py](project.py) checks the shared reader
sections match in both parent projections and binds all staged sources
by digest. The [driver](driver.rs) reuses the recovery harness with
synthetic headers and notes. Lean checks 17 native callback traces and
13 recovery histories with the precise RLP input. Five histories replace
a suffix of a saved session. The results include original callback fields,
spend order, returned item observations, saved counts and marker
purposes. The two test-only RLP writers are enabled for fixture creation.
The [controls](controls.py) require a changed projection and compiled
result for each of 12 edits, detect nine residual source changes and
require the kernel to reject 14 false claims.

The general proofs use the parent models and their assumptions. Receipt
root, tag and empty-leaf values, note decoding and reconstruction, chosen
network, headers, chain data, path outputs and computed state roots are
supplied observations. A recovery session starts from genesis or a
consistent saved index and scan. Marker predecessor lookup is deterministic.
The error model groups causes by kind. A byte list models the borrowed
value of each input, and a trace models observable callback order. The
proof does not describe internal allocation, timing or the implementation
of primitive calls. It assumes normal byte operations, sufficient memory,
the checked projections and compilers. The finite compiled comparisons
test their correspondence with the Lean model.

## Reproduction

From the repository root, supply a matching local node tree in `NODE`
and use the project toolchains with cached dependencies. These checks
consume the parent Lean objects from the same fresh working directory.

```sh
work=$(mktemp -d)
export GOMAXPROCS=2 CARGO_BUILD_JOBS=2 CARGO_NET_OFFLINE=true
export GOPROXY=off GOSUMDB=off GOTOOLCHAIN=local
cd proofs/verification
python3 -B receiptread/project.py "$NODE" "$work/receiptread"
python3 -B receiptread/check.py "$work/receiptread"
python3 -B datarecovery/project.py "$work/datarecovery"
python3 -B datarecovery/check.py "$work/datarecovery"
python3 -B datavisitor/project.py "$work/datavisitor"
python3 -B datavisitor/check.py "$work/datavisitor"
```

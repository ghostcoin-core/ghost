# Native receipt decoding and coin readback

[`blockIff`](ReadBlock.lean) states when the client returns a list of
coin records. The supplied root must match the ordered receipt bytes.
Every receipt must parse, and each coin log must come from a successful
receipt and decode to a recognized layout. The records appear in receipt
order, then log order. The same list of borrowed bytes supplies both the
root operation and the reader.

The public reader returns owned records. Recovery checks the same block,
retains each validated payload by reference and copies the marker from
the temporary topic array. It builds each record when the consumer asks
for it. `deferredIff` characterizes acceptance for this second path.
`deferredFold` proves it produces the same result for any ordered,
fallible consumer, including the first append failure. A malformed
block supplies no records to either path. Lean models the borrowed
slices by their byte contents. Rust checks the descriptor size separately.

## Checked behavior

- [ReadFields](ReadFields.lean) uses the shared [header RLP
  results](../headerparse) with prefix guards taken from the receipt
  reader. The outer list consumes the entire envelope, with an optional
  type byte in `1..127`. The four fields are a status (empty or `01`),
  a minimal gas integer of at most eight bytes, a 256-byte bloom and a
  list of logs. Structural acceptance alone says nothing about which
  transaction types the node admits.
- [ReadTopics](ReadTopics.lean) proves each log has a 20-byte address,
  a list of 32-byte topics and a data string. The inline pair and the
  larger vector preserve all topic bytes in order, including when the
  visitor needs more than two topics.
- [ReadVisits](ReadVisits.lean) and [ReadOrdering](ReadOrdering.lean)
  prove the reader counts every log and invokes the visitor only on
  matching addresses, with the original zero-based log index. Unrelated
  logs still have to parse. [ReadFailure](ReadFailure.lean) characterizes
  all traces. An invalid envelope makes no calls. A malformed next log
  leaves earlier calls visible. Refusal includes the declining invocation
  and ends the trace there. The cursor remains below `2^32`.
- [ReadLayout](ReadLayout.lean) checks topic counts, first matching tag,
  data lengths and marker indexing. [ReadRecords](ReadRecords.lean)
  proves the big-endian indices, leaf, note, amount and salt read back
  from a 468-byte commit. Reveals use 248 or 472 bytes. A 156-byte older
  note is right-padded with zeros to 380 bytes. Policy reveals use 504
  bytes, return the policy address and include a 32-byte instruction
  that does not appear in the record. The receipt parser preserves
  amount words verbatim. Amount admission belongs to a different step.
- [ReadBlock](ReadBlock.lean) connects the trace to coin records,
  including a single successful deposit, failed receipts and arbitrary
  concatenations of accepted receipt lists. A failed receipt can pass
  this check only if it contains no coin log.

## Source correspondence and limits

[project.py](project.py) stages unchanged sections of
[receipts.rs](../../../client/src/receipts.rs), the note padding function
and constants. The [Rust projector](extract.rs) reads the syntax trees
for RLP thresholds, field checks, topic capacity, account selection,
index steps, status and root comparisons, borrowed array sizes, field
read order and iterator order. The runner checks source digests for the
full staged sections, including control flow represented manually in Lean. The projectors,
source selection, standard library byte and integer operations and
compilers remain trusted. There is no formal Rust or Go compiler proof.

[fixtures.go](fixtures.go) uses the node's receipt codec to round-trip
synthetic receipts and its RLP encoder to construct additional cases.
The [native driver](driver.rs) compiles the staged reader and checks
that the owned reader and the iterator agree on records and errors.
Each reader queries each input adapter once, even on a root mismatch.
The Lean kernel compares 47 individual receipts and three ordered
blocks. It checks complete callback arguments, successful log counts,
stop categories and coin records. Error strings and the internal state
of visitor implementations are outside the model. A visitor's answer
is an input at each observed index. Tags and roots are observations.
The package makes no claim about digest behavior, execution validity,
branch selection or how the downstream data visitor interprets a log.

[Controls](controls.py) change 22 translated rules and 12 other parts
of the pinned source in private copies. Seven compiled changes must
alter observations. A one-slot version must preserve all decoded
outputs on the same cases. The kernel must also reject 19 false claims.

## Standalone replay

Use the project toolchains with cached dependencies and set `NODE` to
the matching local node source tree. From the Ghost repository root run

```sh
work="$(mktemp -d)/receiptread"
export GOMAXPROCS=2 CARGO_BUILD_JOBS=2 CARGO_NET_OFFLINE=true
export GOPROXY=off GOSUMDB=off GOTOOLCHAIN=local
nice -n 5 python3 -B proofs/verification/receiptread/project.py "$NODE" "$work"
nice -n 5 python3 -B proofs/verification/receiptread/check.py "$work"
```

The check builds its own copies of the three shared header modules.
It checks the named results against the axiom allowlist from
[check-openings.py](../check-openings.py). No previous proof build is
required. The generated proofs and comparison files stay in the work directory.

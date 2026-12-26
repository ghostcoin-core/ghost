# Rechecking a reveal before submission

A proof may have been built at an earlier tip. This package checks when
`BuiltCoinReveal::encode_for` and `BuiltDataReveal::encode_for` will still
produce bytes and what `encode_tracked` returns. The inputs are an
already built statement, proof bytes, a recovered record and observations
from the current checked chain.

## Results

- [EncodingChecks](EncodingChecks.lean) characterizes success in both
  directions. A coin needs a current settled record with the same chain,
  commitment, tree, position, marker and approved fee. The proof root
  may equal the selected root or a checked root at the original height
  with at least two blocks above it. A missing header or a tip below the
  settlement depth cannot justify a changed root. A data release or
  revocation needs the current unspent record, matching network, chain,
  marker, fingerprint and **exact** recovered root.
- The coin path checks the whole fee word against the approved amount
  and requires a successful coin quote for that amount. The data path
  requests the low 16 bytes, then compares the returned amount with the
  entire 32-byte word. Both paths require a zero upper half. Fee quote
  outcomes are supplied to the model. [Quotes](../quotes/README.md)
  treats pricing separately.
- [EncodingCalls](EncodingCalls.lean) proves when each lookup, price
  request and tracking call is reached. For example, matching the
  selected coin root skips the historical lookup, and the data path
  never performs one.
- [EncodingLayout](EncodingLayout.lean) and
  [EncodingSlices](EncodingSlices.lean) prove the complete packet layout
  under the fixed Rust field widths. Proofs up to 1,638,400 bytes start
  at offset 191. Resizing preserves all supplied bytes and fills the
  unused slot with zeros. The 1,638,987-byte coin frame ends with the
  380-byte note and 16-byte tag. The 1,638,747-byte data frame encodes
  purpose 1 or 2, the final 20 party bytes, zero output, and a 32-byte
  fingerprint followed by 124 zeros.
- [EncodingResult](EncodingResult.lean) links each success to the
  authorized input and exact packet, including the current network and
  digest of those same bytes in the pending ticket. Errors are the first
  failed checks in source order. For instance, data status is checked
  before the built statement's network.

## Checking the Rust connection

From this directory with the repository toolchains, use a fresh work path.

```sh
work=$(mktemp -d)
python3 -B project.py "$work/encoding"
python3 -B check.py "$work/encoding"
```

[project.py](project.py) copies and pins selected production declarations,
method bodies and constants from the client and proofs crates. The
[syntax translator](extract.rs) parses that staged Rust with the project's
locked `syn`. It lowers the ordered predicates, error returns, short
circuits, fee conversions, purpose mapping and vector writes to
`ExtractedEncoding.lean`. It matches supporting branches and wrappers
against specific syntax and rejects unsupported predicates. The proof
checks use this generated program.

[driver.rs](driver.rs) compiles the same production methods in small
fixture containers. Its 38 coin, 26 release and 26 revocation cases cover
size and depth boundaries, competing failures, fee errors and mismatched
records. Each success is compared byte for byte with a second frame
constructed by absolute offsets, and the digest argument and pending
ticket are checked. [EncodingExamples](EncodingExamples.lean) matches all
90 recorded results, calls and comparison flags against the Lean model.
The projection also changes eight separate scratch copies and requires a
different compiled result for each. [check.py](check.py) checks each
theorem's axiom report and asks Lean to reject false claims, including
the actual translation of an altered revocation code.

## Assumptions

The model uses equality labels for networks, big-endian byte strings for
integer fields on the wire, and natural numbers for heights. It models
checked subtraction explicitly. The proof assumes ordinary successful
allocation, Rust byte and vector operations, the selected source
projection and the stated fixed widths. The translator and compiler are
trusted. Differential cases sample their correspondence. Header lookup,
record recovery, proof construction and validity, pricing, and the digest
function are external inputs. Synthetic proof lengths exercise the
encoder only. The results establish neither cryptographic properties nor
submission, inclusion or final settlement.

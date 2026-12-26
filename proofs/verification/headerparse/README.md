# Native header byte parsing

This package checks [ParsedHeader::parse](../../../client/src/header_chain.rs)
and the pure byte decoder and readers it calls in
[seal.rs](../../../client/src/seal.rs). The contract ends at decoded fields.
Chain admission, parent selection, clock rules and the implementation of
the digest are outside it.

## Results

[HeaderPrefix](HeaderPrefix.lean) characterizes one complete RLP item by
independent constructors for a literal, a short item or a long item.
`read_exact` works in both directions and preserves all following bytes.
It combines prefix decoding with the requirement that the entire payload
be present. A Rust prefix alone may describe an incomplete payload.
The long form needs 1–4 nonzero-leading length digits and at least 56
payload bytes. [HeaderInteger](HeaderInteger.lean) proves the big-endian
shift and fold law, bounds every prefix of a bounded integer, and proves
uniqueness with no leading zero. Empty bytes represent integer zero.

[HeaderMachine](HeaderMachine.lean) models the cursor over the original
slice with checked sums, all-item counting, a nested-list flag and at
most 23 retained spans. [HeaderSpans](HeaderSpans.lean) shows why the
same item must fit entirely inside the enclosing list even when the reader
can see a trailing suffix. [HeaderScan](HeaderScan.lean) proves that the
byte budget suffices, that the scan consumes the complete body and that
reading the saved spans recovers exactly the first 23 payloads or fewer.
`machine_decode` relates this scan to the simpler list decoder for any
position bound large enough for the input. `word_independent` compares
the modeled 32- and 64-bit checked sums for inputs shorter than 2³².

[HeaderDecode](HeaderDecode.lean) proves `decode_exact` and `failure_exact`.
A successful input is precisely one complete canonical list of 23 strings
meeting the ordered [field rules](HeaderRules.lean). Each accepted ordered
list of payloads determines one byte encoding, and vice versa. The scanner
checks first-level framing, treating nested payloads as bytes. Malformed
framing anywhere in the body takes precedence over trailing bytes, then
nesting or a wrong count, then any wrong fixed or bounded byte length.
Only then does the first bad integer decide the error. A leading zero wins
over excess width in the same integer.

[HeaderReaders](HeaderReaders.lean) proves preservation of the original
bytes and digest input, parent and difficulty slots, the number and time,
ordered transaction and receipt roots and agreement of the two receipt
readers. Gas limit and used fit 64 bits. A canonical base fee may occupy
32 bytes at parse time. For a parsed header, the fee reader returns a
value exactly when the base fee fits 128 bits.

## Offline replay

With the project Rust and Lean toolchains and the locked parser dependencies
in the local Cargo cache, run from the repository root.

```sh
work="$(mktemp -d)"
python3 -B proofs/verification/headerparse/project.py "$work/header"
python3 -B proofs/verification/headerparse/check.py "$work/header"
```

[The projector](project.py) pins the selected Rust fragments, generated
definitions and compiled observations. [The extractor](extract.rs) uses
the repository's locked `syn` version to translate the field table, slot
indices, tag ranges, bases and comparisons. It matches the remaining
statements against supported Rust syntax. [The driver](driver.rs) compiles
the selected functions unchanged, substituting a fixed marker that records
the bytes passed to the digest. It checks that a successful parse borrows
the original slice and that all readers agree on rejection.

[Replay](HeaderReplay.lean) compares 97 synthetic headers, including 12
successes with every retained offset, the public field outputs and the
optional fee. All six error categories occur. [Examples](HeaderExamples.lean)
uses Lean's evaluator for all 97 headers and kernel reduction for the
first success, first failure and 30 prefix cases. The [checker](check.py)
checks the axiom dependencies of 90 results, rejects 24 false claims,
requires eight edited Rust decisions to change both compilation results
and Lean definitions, and rejects nine unsupported statement changes.

The source projection and the correspondence of the handwritten Lean
control flow to the checked Rust syntax are trusted. The compiled examples
exercise that correspondence on finite inputs. The model assumes standard
Rust byte, slice, integer and copying semantics, valid in-memory slices
and successful allocations. The digest is an arbitrary function of the raw
bytes. No production header, live service or chain state is required.

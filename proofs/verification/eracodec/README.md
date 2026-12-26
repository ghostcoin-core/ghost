# Era1 iterator equivalence

The typed iterator owns the three compressed readers for a header,
body and receipts. It resets each reader for the next record. The raw
iterator returns readers to its caller and continues to allocate fresh
ones. Both paths open a separate total-difficulty section.

## What is proved

- [CodecReset](CodecReset.lean) shows that resetting a decoder restores
  the fresh input, error status, buffer indexes and stream-header flag.
  There is no pending output even when earlier fields were skipped,
  partially consumed or returned an error.
- [CodecSections](CodecSections.lean) checks the order and offsets of the
  four section reads. A failure stops the read at exactly that prefix.
- [CodecCursor](CodecCursor.lean) and [CodecHistory](CodecHistory.lean)
  compare every call with a fresh-reader reference, including retries
  and exhaustion. Index failures return false. Section failures return
  true with all four outputs cleared. Both retain the current cursor.
  The public error accessor suppresses exact EOF.
- [CodecValues](CodecValues.lean) models the first header, body or receipt
  error and the independent total-difficulty result. Import `CodecValues`
  to use `Ghost.EraCodec.samePairedRows`. Supply the decoding functions and
  a row constructor from index, block, receipt group and total. The ordered
  collection requires a final stop and rejects partial observations.
  File count, digest, parent links and eligibility checks remain with the
  archive consumer, including the case of a suppressed EOF.
- [CodecWork](CodecWork.lean) counts reader creation on successful runs.
  A nonempty scan creates three private readers. A raw scan creates
  three per record. The projected capacities of their two backing
  buffers sum to 142,030 bytes per reader. These counts exclude allocation
  rounding, decoded records, file sections and all other process memory.

## Source correspondence

Run `python3 -B project.py NODE OUT` and then `python3 -B check.py OUT`
from this directory with a fresh output directory. The projector checks
the Go AST of the iterator, section reader and the selected Snappy
dependency. It translates field tags, offsets, control flow choices,
reader initialization and capacity constants. The test overlay records
46 transitions in 12 raw and decoded runs over a two-record archive.
[CodecCases](CodecCases.lean) checks actual metadata offsets, return
values, positions, errors and reader reuse. The Go tests additionally
compare encoded output, retained streams and multi-chunk bodies.

The model assumes stable input within a call, exclusive access to each
typed iterator, representable signed file offsets, successful allocation
and ordinary Go library behavior. Decoding must depend only on its
section and observable start state, and returned values must own their
data. The proof abstracts decompression, RLP internals, archive index
contents and the compiler. Synthetic account fields in the fixtures
exercise serialization only.

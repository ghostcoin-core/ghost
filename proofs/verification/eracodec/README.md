# Era1 archive bounds and iterator equivalence

The typed iterator owns the three compressed readers for a header,
body and receipts. It resets each reader for the next record. The raw
iterator returns readers to its caller and continues to allocate fresh
ones. Both paths open a separate total-difficulty section.

## What is proved

- [CodecInterval](CodecInterval.lean) derives the exact metadata conditions
  for successful word reads. The count is 1 through 8,192, the index fits
  in the file, and `start + count ≤ 2^64` in natural numbers. It bounds
  the signed positions of the start word and the requested offset. A
  relative offset must leave eight bytes before the index for a header.
- [CodecAccess](CodecAccess.lean) follows seek, count, start and offset
  reads through the guards. It proves that reached I/O errors propagate
  and that `Open` requests a close upon a failed `From`. Direct `From`
  leaves the caller's file open. After success the caller closes the Era.
  For valid index entries on ordinary ranges, the lookup agrees with the
  earlier implementation through selection of the first section.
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
- [CodecRange](CodecRange.lean) proves that both iterator modes visit
  every height once and stop on a file with readable indexed sections.
  `archiveHeights` starts with successful metadata reads. `exactRows`
  additionally takes the decoding result for each record. `ordinaryRun`
  compares the earlier wrapped guard with the corrected reference on
  ordinary ranges with the same index and section responses, including
  retries. When the last height is `2^64 - 1`, `terminalMax` and
  `lastLookup` show why the old guard stopped too soon. The new cursor
  reaches that height, wraps to zero and stops without a further read.
- [CodecWork](CodecWork.lean) counts reader creation on successful runs.
  A nonempty scan creates three private readers. A raw scan creates
  three per record. The projected capacities of their two backing
  buffers sum to 142,030 bytes per reader. These counts exclude allocation
  rounding, decoded records, file sections and all other process memory.

## Source correspondence

Run `python3 -B project.py NODE OUT` and then `python3 -B check.py OUT`
from this directory with a fresh output directory. The projector checks
the Go AST of the archive, iterator, section reader and selected Snappy
dependency. It translates interval checks, field tags, offsets, branches,
reader initialization and capacity constants. The test overlay records
46 transitions in 12 raw and decoded runs over a two-record archive.
[CodecCases](CodecCases.lean) checks actual metadata offsets, return
values, positions, errors and reader reuse. It also checks 18 probes of
five builder-produced archives against both iterator modes and single
block reads, plus the four file ownership and open result combinations.
The Go tests cover a full 8,192-block interval, invalid metadata and
offsets, encoded output, retained streams and multi-chunk bodies.

The model assumes the initialized `MaxEra1Size` value of 8,192, decoded
uint64 words, signed int64 file lengths and relative offsets, representable
section-reader offsets, exclusive iterator use, successful allocation and
ordinary Go library behavior. Responses are stable within a call and
across the complete successful scans in `archiveHeights` and `exactRows`.
Close denotes a call to the backing file, whose result is external.
Decoding must depend only on its section and observable start state, and
returned values must own their data. The proof abstracts decompression,
RLP internals, index contents and the compiler. Synthetic account fields
in the fixtures exercise serialization only.

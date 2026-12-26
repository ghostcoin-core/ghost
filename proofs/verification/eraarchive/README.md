# Historical archive replay

`EraComplete.restore` links the file and record checks to
`ReceiptImport.writeAncient`. For a successful sequential replay from
genesis, the modeled freezer trace is the original block and receipt
sequence in order, with at most one initial genesis write. Every nonempty
flush issues one sync, uses the ancient writer throughout and publishes its
last key. `EraStops` separates an interrupted insert from a completed
one, and gives the prefix of receipt calls reached if a header or receipt
step fails. A failed sync in the current batch publishes no snap head.
The header may already be ahead. A cleanup error can follow publication.

`EraSchedule` proves that successful flushing preserves order and
multiplicity across files. Each batch has at most 128 blocks. Estimated
payload over 8 MiB is possible only for a singleton. For entries of at
most 65,535 estimated bytes, `exactSyncCount` gives the sum of the
per-file block counts divided by 128 and rounded up, excluding an input
genesis record. This counts calls. It does not model elapsed time or
bound total process memory.

`EraExport` proves that every height from the requested first height
through the clipped last height appears once, including the endpoint.
Clipping uses the higher of the executed and snap heads. Given the step
and range guards, the loop can always stop before an unsigned wrap.

## Correspondence

The archive job follows `receiptimport` and `eracodec` and imports their
checked objects. `EraDecoded.decodedReplay` gives the same rows, accepted
sequence and storage behavior under the modeled fresh and reused readers.
Successful inputs need one iterator stop per file. The scratch-space result
counts the two backing arrays in each private decoder, excluding heap
rounding and all other allocations. `EraExample` instantiates the theorem
on two synthetic records with all its premises discharged in Lean.

`EraIndexed` follows the height from the index through each decoded row.
For admitted metadata, stable readable sections and successful field
decoding, the row indices are precisely the declared range. The extra
iterator call stops even if the last height is 2⁶⁴ − 1. A one-row example
at that height has a checked decoder result. The storage theorem also
needs the ordinary chain, file and write checks to succeed.

`project.go` translates the sizing constants, cutoff, batch comparisons,
head selection and iteration bounds. It checks the remaining function
shapes after normalizing these expressions. The mapping of other Go
operations to the model is reviewed code. `project.py` also checks source
digests and compiles the actual import and export functions with a test
overlay. The results include ten size boundary traces, the 257-record
case, three exported files, database reads, byte-for-byte re-export and
an injected second-sync failure. A separate Go test closes and reopens a
database containing signed transactions. False conclusions, translated
changes and unsupported source changes must fail their checks.

The proofs use the initial archive limit, representable decoded sizes,
decoded entries with present blocks and transactions and no sidecars,
observed digest and root comparisons, accurate database observations,
and the stated header and writer outcomes. An interrupted call must
leave a distinguishable snap hash for the readback guard to reject it.
The sequential model assumes stable input and no concurrent changes to
the chain. It does not verify block execution, compression, hash
implementations, filesystem durability or atomic replacement of the
archive directory.

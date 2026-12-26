# Archived range reads

Run `python3 project.py <node-dir> <out>` followed by `python3 check.py <out>` from this directory. Use a fresh output directory. The package is independent of sibling Lean artifacts. For downstream proofs import `FrozenBridge` and open `Ghost.FrozenRange`.

## Results

- `indexed_request` connects the retained file offset, visible tail, normalized index window, checked file spans, stored bytes, declared decoded lengths and ordered answer. It assumes a present range and consistent index entries. `complete_request` also works with a supplied index reader.
- `gate_exact`, `index_bounds` and `machine_index` give the precise count after clipping, positive row count, both endpoints for each item and the index read bound. `same_when_representable` establishes agreement with the former comparison for representable exclusive ends. `last_at_maximum` exhibits the wrapping comparison separately.
- `both_limits`, `fit_prefix` and `fit_budget` cover arbitrary finite rows. The result is the longest ordered prefix respecting the stored and decoded byte limits. Zero disables both limits. The first present row is always selected, even when oversized.
- `identical_spans` and `same_read_trace` compare the former deferred reads with the new grouping, including empty records at a boundary or a byte-limit stop. `one_run` proves that a complete single-file run takes one read. `exact_storage` and `separate_exact` establish the size and content of the combined buffer and its rows.
- `append_isolated` and `next_view` cover the full slice bounds of a raw row, including an empty row. Raw results may retain the shared array for the selected range. Appending cannot overwrite neighboring data under standard Go append semantics.
- `physical_error_first`, `index_error` and `decode_error_first` give failure results without a partial answer. `returned_headers` and `incomplete_headers` cover the archive suffix of `ReadHeaderRange`, its two MiB limit and the reverse order after the live prefix. `one_archived_item` includes the oversized first item.

## Correspondence and assumptions

The projector verifies pinned sources and matches the complete normalized Go syntax of nine typed functions. It translates the availability, clipping, file, byte-limit, grouping and header predicates, the six-byte index width, the header byte limit and the raw slice bounds. It rejects 48 independent changes to the matched syntax.

A compiled overlay creates temporary compressed and raw tables. It captures the retained index, data files, codec examples, read sizes, wire bytes, output rows and raw capacities. The checker compares 28 observed requests, including trimmed files, hidden entries, short reads, closed tables, empty rows and missing files. It checks 68 general results and the 28 observations against the shared kernel axiom allowlist, then rejects 20 false claims and ten altered generated rules.

The loop translations and their connection to the pinned Go methods are reviewed models. The proofs assume stable file mappings and contents during a locked read, a physically representable index, valid offsets and consecutive records, machine-representable sizes and sums, and successful allocations. File and codec responses are inputs. The model takes the result of the decoded-length query as supplied. Correct Snappy decoding, byte-order library operations, Go runtime and file system semantics, lock implementation and crash persistence remain outside the proof. Malformed indices and resource exhaustion are outside the well-indexed theorem. The older read strategy is a reference model. The executable checks run the pinned reader.

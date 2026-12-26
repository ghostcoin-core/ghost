# Fork choice after an ordinary block write

This package checks the proof-of-work decision in `core/forkchoice.go` and
connects it to the [block data](../storage/README.md),
[publication](../publication/README.md) and [fresh import](../importer/README.md)
proofs. Run `scripts/check-protocol.sh --imports /path/to/ghost-node` from
the repository root. The final argument is a local Git repository with the
pinned commit. Omit it to fetch the pin.

## Scope

- [ChoiceRule](ChoiceRule.lean) characterizes missing totals, greater and
  lesser work, equal-work height preference, ordered preservation callbacks
  and the exact condition for sampling a tie. A preserved current block
  wins when both callbacks return true. A sample equal to one half leaves
  the current head in place.
- [ChoiceChain](ChoiceChain.lean) proves that a finite sequence keeps an
  input with maximum work and minimum height at that work. Reordering the
  candidates preserves this score. The selected hash may change.
- [ChoiceStore](ChoiceStore.lean) derives the candidate total from the
  acknowledged batch and the parent total. It proves when an accepted
  import becomes canonical or side, including the direct extension case,
  and gives the exact traces on write, comparison and reorganization errors.
- [ChoiceTrace](ChoiceTrace.lean) shows how the resulting publication
  statuses determine the sequence of head updates. Every ordinary
  comparison that finished with a canonical or side status contributes
  its block. The resulting head dominates each such block and the initial
  head. Other outcomes contribute no completed comparison.

## Correspondence and limits

[project.go](project.go) reads the Go syntax trees, checks the two
difficulty lookups, early exits, callback order, tie expression and
profile restrictions, and emits [ChoiceLayout](ChoiceLayout.lean) with
the selected comparisons. The projection assumes nonnegative totals,
the heights read as unsigned 64-bit numbers and a Ghost profile with the
terminal transition and ECBP-1100 disabled. It does not model other
profiles. The surrounding file digests, Go parser, projection, compiler
and runtime are trusted.

[record_test.go](record_test.go) supplies ordered header lookups and
observes the actual method on the test profile. The 900 cases include
missing totals, adjacent totals above 256 bits, zero and maximum heights,
all callback combinations and samples below, at and above one half.
[ChoiceCases](ChoiceCases.lean) checks all recorded rows. The runner
also checks the set of kernel results and rejects false examples,
unsupported Go edits and changed projections.

The storage and publication records must describe the same execution.
`Linked` states the call and error correspondence. `Observed` requires
unique preimage keys and visibility of acknowledged writes. `Matches`
relates the current head, its observed total and the supplied parent
total to the comparison. The model uses the returned callback and draw
values without making a probability claim. It excludes critical stops
from ordinary returns and assumes the outcome of any reorganization.
It proves neither crash durability nor network finality.

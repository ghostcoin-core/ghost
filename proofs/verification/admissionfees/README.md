# Header fees at payment and data admission

This package replaces the fee callbacks in [coin admission](../coinadmission)
and [data admission](../dataadmission) with a calculation over raw header
bytes. It treats the construction and submission tips separately. For data,
the user can also have obtained the offer before either call.

## Checked results

* [FeeHeaders](FeeHeaders.lean) uses the [header parser](../headerparse)
  to read gas limit, gas used and base fee. `readAt`, `words` and `present`
  connect the parser to the checked tail index. `sevenHeaders` proves that
  preserving the last seven lookups at a fixed tip preserves the entire
  outcome, including the error. The arithmetic results cover the parent
  target, checked growth, rounded fall, class gas and total bounds.
* [FeeChecks](FeeChecks.lean) proves the exact success conditions for a
  fresh offer and a supplied payment in `fresh` and `requested`. A current
  match needs no prior header. A previous match needs the preceding window,
  its readable reference, the legal amount and enough cover for the child.
  `nodeIff` retains the native word and availability checks when relating
  the result to [quotes](../quotes) and the [node fee model](../bundle).
  `accounted` proves that exactly one reference is chosen, that it is the
  child or an available header, and that burn plus tip equals the payment.
* [FeeWindows](FeeWindows.lean) proves `repriceIff` for any replacement
  branch, including an earlier tip. The original reference price must equal
  the current or readable previous price, the new calculation must fit, and
  the amount must cover the new child. `stillCovered` specializes this to an
  unchanged reference through the next window. A price can recur later.
* [FeeAdapter](FeeAdapter.lean) fixes the check to the exact unsigned
  16-byte amount. [FeeCoin](FeeCoin.lean) proves `coinLifecycle` through
  approval, the supplied prover result and tracked submission. `rawCoin`
  reads the actual fee at byte 159, proves it is the original fresh quote,
  and relates it to the new branch's accounting, payout and change.
* [FeeData](FeeData.lean) proves `dataLaunch` and `dataSubmission` for
  caller-specified amounts. `dataReturns` rules out a different successful
  return value. `dataRepricing` checks a fresh offer at both later tips.
  `rawData` reads the submitted fee, bounds it by the reserve and proves
  cover at both tips and accounting at submission. These proofs apply to
  reveal and revocation. A successful price check still leaves record,
  ownership, root and proof requirements in force.

## Correspondence and limits

[The projector](project.py) stages the relevant functions from
[fees.rs](../../../client/src/fees.rs), [header_sample.rs](../../../client/src/header_sample.rs),
[spend.rs](../../../client/src/spend.rs) and [data/wire.rs](../../../client/src/data/wire.rs).
[The Rust syntax reader](extract.rs) inspects the selected methods, resolves
the size, gas and amount constants and emits arithmetic, comparisons and
failure branches. The correspondence of the handwritten control flow,
checked arithmetic lowering and adapters to Rust is trusted. Exact source
and output digests also bind syntax outside the translated expressions.

The Rust driver compares both classes on 41 synthetic tails. Every row
checks lookup and parsing from raw RLP in the Lean evaluator, with four
full byte comparisons repeated in the kernel. All 41 sets of observed fee
fields and outcomes are replayed in the kernel. The linked driver connects
the sibling packages' public construction gates and tracked encoders to
the concrete fee calculation. It checks 18 payments, 18 data reveals and
18 revocations, including replacement roots and fingerprints, prior fees, spent records, and adjacent values at the cover boundary. Successful packets are
checked at fixed offsets in Rust. The Lean comparisons check the requested
fee and the stage and reason for rejection or success. Thirteen changed Rust
rules must change both a compiled answer and a projected equation. Eight
other edits test source pins. The combined run also rejects 26 false claims.

The proofs assume normal Rust integer, byte and slice semantics, successful
allocation, native word sizes and a tail whose length fits its count and
index width. Each tail, tip identity, root lookup and record must describe
the same immutable snapshot for that stage. Header authentication, chain
selection, settlement, openings, ownership, prover replies and digest
results are external observations. The fixtures use synthetic status and
root observations. They include incomplete or inconsistent histories to
exercise errors. They establish neither consensus validity nor eventual
inclusion. Node agreement concerns the existing fee model under the same
header references and parameters.

## Replay

Run from `proofs/verification` with the repository toolchains and cached
Cargo dependencies. Use checked sibling directories from the same run in
`$work`. Both modes need `headerparse` and `revealencoding`. Coin adds
`coinrecovery` and `coinadmission`. Data adds `dataadmission` and its normal
prerequisites. The default mode uses both.

```sh
python3 -B admissionfees/project.py "$work/admissionfees"
python3 -B admissionfees/check.py "$work/admissionfees" both
```

Use `coin` or `data` in place of `both` to check just one admission path.
The native projection is shared. The checker reuses completed `bundle`
and `quotes` stages when available, or compiles the needed static lemmas.
It compares sibling sources, object copies from their control checks,
build timestamps and direct imports. Use a new output directory on each
run. The checker assumes a trusted local build directory and toolchain. For data it rechecks the five admission modules
through `AdmissionWire` against the full header reader. In the temporary
`AdmissionTypes` copy only, the unused visitor import is replaced with
`HeaderReaders` to avoid importing the receipt reader's smaller header
module under the same name.

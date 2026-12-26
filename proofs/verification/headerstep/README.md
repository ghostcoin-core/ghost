# Native header admission and batches

This package checks the transition from [parsed header bytes](../headerparse/README.md)
to held records and the selected route in
[HeaderChain](../../../client/src/header_chain.rs). It covers `add_header`,
the pre-parsed and saved-header entry points, `add_parsed_headers` and
the optional `parallel-headers` path. It starts at a trusted record.
These methods have no gas or base-fee gate.

## Checked behavior

- [StepExtension](StepExtension.lean) and [StepAdd](StepAdd.lean) connect
  the decoder's result to the stored parent. An existing label returns
  `AlreadyHeld` before parent lookup. A fresh header needs a held parent,
  its exact checked successor number, a later timestamp below 2⁶³, the
  supplied required value and a representable 256-bit total. The ordinary
  path checks key availability and the supplied verification result before
  the final clock gate. That gate uses saturating addition. The saved path
  skips the key and verification calls and repeats the other checks.
- [StepHistory](StepHistory.lean) proves that a newly held record has the
  original input bytes, exact parent, number, timestamp and work. Older
  records remain available. [StepRoutes](StepRoutes.lean) proves that,
  starting at a trusted record with representable work and assuming
  positive increments, every accepted step preserves the trusted anchor,
  a linked route for each record and a tip with maximal recorded work.
  [StepPublish](StepPublish.lean) connects the published route and outcome
  to the [existing selection proof](../best/Selection.lean), including
  equal totals, direct extensions and replacement counts.
- [StepSerial](StepSerial.lean) characterizes the entire result in both
  directions. The returned statuses cover exactly the accepted input
  prefix, including duplicates. If an error follows, the failed element
  and all subsequent elements leave the held set and active route unchanged.
- [StepPlan](StepPlan.lean) proves that a speculative run is a prefix of
  at most eight headers with a common seed label. It distinguishes an
  existing record from a repeated label inside the run. The first future
  member may be checked but ends the run. [StepGroup](StepGroup.lean)
  pairs each result with the corresponding candidate in input order.
  [StepBatch](StepBatch.lean) proves the complete grouped trace equals the
  serial trace if each reached run shares its observed key whenever the
  first key exists. The one-worker fallback needs no such hypothesis.
  [StepInheritance](StepInheritance.lean) gives a sufficient local condition
  on consecutive same-seed parent links in the supplied input.

## Reproduction

From the repository root, use the project Rust and Lean toolchains and the
locked `syn` and Rayon dependencies in the local Cargo cache.

```sh
work="$(mktemp -d)"
python3 -B proofs/verification/headerstep/project.py "$work/step"
python3 -B proofs/verification/headerstep/check.py "$work/step"
```

[The projector](project.py) stages the unchanged parser, arithmetic,
transition and reader fragments. It recompiles the parent parser projection,
uses the client's locked Rayon dependency for grouped runs and pins the
translated guards and compiled observations. [The extractor](extract.rs)
reads the time and batch bounds, check flags, admission comparisons and
grouping conditions from Rust syntax. It matches the surrounding
statements, loop order, calls, arguments, arithmetic and mutations.

[The driver](driver.rs) compares 50 synthetic sequences and 12 raw inputs
in the serial build and with one and two Rayon workers. It checks the
ordered outcomes, first error, held records, active route and total,
including competing branches, repeated labels, boundaries, early errors
and overflow. Key lookup and check counts distinguish the grouped path.
[StepReplay](StepReplay.lean) uses compact labels for the sequence records
after Rust verifies the decoded fields, and full input bytes for the raw
cases. [StepExamples](StepExamples.lean) checks all cases in Lean's
evaluator and separately checks 11 sequences and three raw inputs in the
kernel. [The checker](check.py) rebuilds the direct parser and selection
modules and the checked-addition definitions from [clock](../clock/WorkAddition.lean).
It checks axiom dependencies for 93 local results, exercises eight altered
Rust decisions, rejects eleven structural edits and requires 26 false
claims to fail.

## Boundaries

The handwritten correspondence to the checked Rust syntax, the staging
tools, Rust primitive operations, representable indices, successful
allocations and ordered Rayon collection are trusted. A route in the model
witnesses the stored parent links. Hashes are supplied 32-byte labels with
ordinary equality. Required values, seed labels, branch key lookups and
verification results are stable external observations. The saved path
assumes that the caller previously verified its retained headers. The
result covers the held records and selected route, excluding cache
contents, worker timing, speculative side effects, persistence, the clock
source, the trusted-start constructors and cryptographic implementations.

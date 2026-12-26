# Confirmation against a selected header

A wallet retains the digest of the approved transaction. A sampled
chain supplies the full header at the claimed height. A full header
chain can also hold side branches, so its caller must name the block
that is currently best at that height.

This package checks [confirmation.rs](../../../client/src/confirmation.rs)
and [reveal.rs](../../../client/src/confirmation/reveal.rs). It covers
complete ordered lists, before [display](../display/README.md) or
[retry](../retry/README.md) decisions. It reuses the
[best-branch proof](../best/ReceiptDepth.lean) for rechecks. The
[paired trie proof](../inclusion.md) handles individual proof paths.

## Checked decisions

- [PairedLists](PairedLists.lean) proves `pairIff`. Both lists have
  equal counts from 1 to 4,096. Each has its own 64 MiB limit, with no
  empty item. Both ordered roots must match this header. Exactly one
  transaction has the expected digest. The returned receipt is at its
  zero-based position. `sentBytes` and `uniqueConfirmation` state the
  extra digest or root binding needed to compare different inputs.
- [TypedEffect](TypedEffect.lean) checks matching type bytes, the
  1,024-byte receipt limit, successful execution status and exactly one
  log with the expected account and topics. Even an unrelated extra
  log prevents confirmation.
- [ConfirmedAction](ConfirmedAction.lean) proves success conditions for
  `PendingReveal::confirm` and `CommitFunding::confirm`. The former
  checks a coin remainder and payout or a data purpose and party. The
  latter checks the retained payment, sender and scheme, the signed
  digest, the commit amount rule and the appended fields.
  [ConfirmationFrame](ConfirmationFrame.lean) proves offsets and lengths
  for the checked fields of arbitrary fixed-width payloads.
- [SelectedHeader](SelectedHeader.lean) distinguishes an active but
  shallow block from an orphan. A successful settled check needs its
  full header, the same network and block hash, and two blocks above it.
  `countBridge` connects this to at least three confirmations on a
  linked path. `orphanError` proves the block error on replacement.
  A parent hash alone cannot establish inclusion or depth.
- [FullHeader](FullHeader.lean) covers `CoinAction::confirm`. It checks
  the best hash, the genesis hash when available, the held header, the
  coin action and its approved output. `lostFullConfirmation` excludes a
  displaced header even if the client retains its bytes. A chain pinned
  above genesis relies on the caller's trusted network choice.

## Source comparison

[project.py](project.py) copies the two complete confirmation modules
unchanged and extracts the header decoder, receipt reader, coin record
parser, funding checks and header accessors. It pins those inputs and
the shared branch definitions. The receipt projection includes the current
borrowed log parser and its conversion to a coin record.

[driver.rs](driver.rs) constructs deterministic public fixtures. Lean
compares the sampled and full-header results in each of 220 cases,
nine rechecks of one inclusion, seven budget boundaries and seven positions in a
4,096-item block. The large cases use adapters that reject a second
read of any item. Eight changed copies must compile, run and disagree
with the baseline, including a version 2 log treated as a short reveal. [check.py](check.py) also requires rejection of 20
false Lean statements.

The proofs quantify over the Lean model. The source and compiled checks
provide correspondence on the tested inputs. Chain selection, decoding
outcomes, signature and proof checks, digest binding and the root
functions remain assumptions. The harness uses opaque equality tokens
for complete strings and ordered roots. The upstream encoding and
signature verifiers supply synthetic results. Header and receipt byte
parsers run in Rust. The checks do not establish cryptographic strength,
execution validity, finality, future availability or an unspent balance.

## Reproduce

With the repository's Rust and Lean toolchains, run both commands from
this directory with a fresh output path.

```sh
work="$(mktemp -d)/confirmation"
python3 -B project.py "$work"
python3 -B check.py "$work"
```

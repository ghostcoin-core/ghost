# Salted coin and data commit bodies

A successful public preparation in the Rust client fixes the destination,
value and 446 bytes passed to funding. Given enough intrinsic gas, the
node's two commit gates agree on the result. Conversely, for a selected
coin or data entry, every accepted byte string and value identify exactly
one valid [Deposit](../Deposit.lean). The same wire can serve either
entry. The destination determines the rule for the amount.

## Checked statements

- [BodyCodec](BodyCodec.lean) proves the split and copy sizes, both
  directions of the writer and parser correspondence, the note slice and
  the exact image of the framing check. The Go writer rejects a zero
  lookup tag. Only the parser and preparation guards reject a zero
  fingerprint.
- [BodyAdmission](BodyAdmission.lean) proves the rejection order for an
  arbitrary byte list and optional integer. Length or version comes
  first, then fingerprint, lookup tag and value. A coin requires
  `0 < value < 2^96`. Data requires exactly `250000000000000000` wei.
  The client amount constructor alone admits zero. The coin preparation
  guard excludes it. A gas calculation error or insufficient limit
  precedes body parsing in `checkCommit`.
- [BodyDeposit](BodyDeposit.lean) constructs fixed byte arrays from any
  accepted octets. `acceptedIff` and `representsUnique` connect the result
  to the existing deposit definition and uniqueness theorem. This is an
  image theorem about public fields. It implies nothing about whether a
  particular key could generate them.
- [BodyHandoff](BodyHandoff.lean) starts from the return value of the
  public part of preparation. `preparedHandoff` checks both gates, the
  native amount and note views, and exactly which slot is filled on a
  fresh state transition. `noAssignment` covers refusal and calls outside
  these entries. `debitGuard` proves the amount tested against the sender's
  available balance.
- [BodyReceipt](BodyReceipt.lean) proves that padding the client u128 to
  32 bytes produces the node word. `applied` relates the ordered inputs
  to an arbitrary digest function, the balance check, total-in addition,
  debit and lookup tag to a valid deposit. For a successful append with
  a representable location it gives the receipt data and the leaf, note
  and salt read by the current salted history branches. The 468-byte
  coin receipt carries the amount at bytes 40 through 71. The 436-byte
  data receipt omits the amount.

## Source and observations

[project.py](project.py) stages the original shared definitions and nine
supporting theorems, including `Deposit.payload`, `payloadUnique`,
`wordRoundTrip` and `receiptSizeOfDeposit`. No prior proof build is needed.
[extract.rs](extract.rs) uses `syn` to read the native writer, note slice,
amount and reserve checks, public preparation guards, destinations and
leaf argument order. [extract.go](extract.go) reads Go ASTs for the
builder, parser, value rules, routing, state assignments, application
operands, log construction and history slices. The replay pins both
translations, the selected Rust sections and normalized Go declarations
or caller branches. Untranslated scaffolding, the projectors, source
selection, compilers, byte copy and big-endian library semantics remain
trusted. The checks relate these projections to the source, without a
formal semantics for the complete languages.

The [Rust driver](driver.rs) compiles the production serializer, note
reader, amount methods and leaf call sites over eight public patterns.
It records the arguments of the opaque leaf function. Go test overlays
pass the resulting bytes through `LookupCommitData`, both parsers,
`ValidateCommit` and `checkCommit`. The 59 rows include boundary amounts,
missing and negative values, reserved fields, old widths and versions,
and simultaneous failures. A transaction's nil amount normalizes to
zero in the pool wrapper. The direct parser and state gate receive nil.
Both representations give the same rejection for these entries.

Thirteen accepted rows exercise an empty account and a funded account
in a fresh in-memory database. The checks compare decoded fields, actual
lookup entry, balance, totals, full log bytes and `HistoryRecords`.
[BodyFixtures](BodyFixtures.lean) and the generated `ObservedBody` replay
the eight complete wires, ten client amount cases and all 59 normalized
gate decisions and receipt lengths in the Lean kernel. [Controls](controls.py)
alter 22 translated choices and six pieces of surrounding syntax on
isolated copies. The kernel must also reject 17 false claims.

## Boundary

The inputs are already public fingerprints, salts, notes, lookup tags
and values. Key generation, randomness, note encryption and digest
behavior are external. The public completion model checks the guards
and field assignments after those calls return. It does not model
the contents of the note. Gas is an observed input here. The pool and
state claims concern their commit gates, conditional on reaching them.
The receipt statements assume successful storage and the current
single-topic branch, with emitter, topic and location supplied. Other
transaction checks, state persistence, rollback, historical formats,
execution of the digest primitive and total-word arithmetic are outside
this package.

## Offline replay

Use the repository's Lean 4.24.0, Rust 2024 edition compiler, pinned Go
toolchain, cached dependencies and the matching local node checkout.
Select a fresh work path for each run. The first command below prepares
an unused path in a new directory.

```sh
work="$(mktemp -d)/commitbody"
export GOMAXPROCS=2 CARGO_BUILD_JOBS=2 CARGO_NET_OFFLINE=true
export GOPROXY=off GOSUMDB=off GOTOOLCHAIN=local
nice -n 5 python3 -B proofs/verification/commitbody/project.py "$NODE" "$work"
nice -n 5 python3 -B proofs/verification/commitbody/check.py "$work"
```

The runner checks the axiom report for each named result. Only the
standard Lean axioms allowed by [check-openings.py](../check-openings.py)
are accepted. The source tree and supplied node checkout stay unchanged.

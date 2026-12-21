# From a signed deposit to its spend

The [balance theorem](funds.md) requires evidence that a payment
consumed a particular deposit and that any subsequent payment used
its change. A second deposit can have the same amount. These checks
identify the original by its opening and recorded position.

## What the checks cover

[The node projection](project-deposit.go) checks the top-level commit
dispatch, version and lengths, amount tests, call data parser and log
fields. [Deposit](Deposit.lean) proves uniqueness of the decoded fields
given the destination, amount and complete payload. The deposit log
identifies the tree, position, commitment, value, note and salt under
the format conditions. The lookup tag is in the transaction only.
A data deposit has a fixed reserve, so its log omits the amount.

[Origin](Origin.lean) connects the recorded commitment to the first
payment via the position and a path to the selected root. The path
can refer to a later state of the tree. The verifier still has to
authenticate that tree, the deposit record and the selected history.
The proof assumes binding only for the compared messages.

## Checking the examples together

Run `scripts/check-spend-once.sh --openings` as in the
[opening guide](openings.md). In the same run, both Rust revisions
check the full constraint traces and compute the observed digests.
They must export the same bytes. Lean checks the following links.

- [Observed](Observed.lean) builds one finite function for all the
  example messages. A message key contains the bytes and a high
  sentinel byte. [PackedRows](PackedRows.lean) proves the packed
  reads agree with the bit columns even across a block boundary.
- [LeafCases](LeafCases.lean) connects the fingerprint to the
  commitment. [PathCases](PathCases.lean) checks both child inputs,
  the direction, selected child, digest and public root through 32
  levels. [BoundRows](BoundRows.lean) shows that the input, change,
  marker, membership, public binding and data field checks are
  simultaneously satisfiable across the seven envelopes.
- [DepositCases](DepositCases.lean) reconstructs all three deposit
  payloads and logs. [FundedCases](FundedCases.lean) links all three
  first coin alternatives to one deposit. Both data operations refer
  to the second data deposit and include the first as the sibling.
  The runner moves just the original coin's recorded position in a
  temporary copy. The kernel must reject the position check.
- [SeriesCases](SeriesCases.lean) links the change of both the claim
  and the partial payout to its later spend. `fullProjection` applies
  `fromDeposit` to the partial payout, its change spend and the modeled
  failed, discarded and duplicate attempts in the balance example.

The finite function witnesses these examples only. No property of
unknown messages follows from it. The general statements are parametric
in the digest function. The proof does not establish the security of
that function, proof system soundness, signature validity, compilation
or network finality. The journal and fee terms used for the accounting
example are modeled. The separate node tests use actual proof bytes
and simulated seals.

## Reproducing the public inputs

[The deposit examples](node-deposits.txt) contain the isolated signed
coin deposit and the two signed data deposits, in that order. At node
test revision `72861b7548e3f5b9a841ae8c9d5059ac38056416` run both
fixture commands in the opening guide. Use the first block of the
partial payment branch in `TestRealProofOrdinaryAlternatives` and
the common deposit block in `TestRealProofDataAlternatives`. These
tests authenticate both transaction and receipt at the same position
under each fixture header before reading the log.

Each line starts with the case name. The remaining fields are hex in
the order below.

1. Transaction call data, 446 bytes
2. Transaction value, 32 bytes in big-endian order
3. Log address and sole topic, 20 and 32 bytes
4. Log data, 468 bytes for a coin or 436 bytes for data
5. The corresponding block header's coin or data tree root, 32 bytes
6. The destination of the transaction, 20 bytes

The public salt agrees with the opening in these examples. An arbitrary
commit's public salt and note are supplied by its sender. Validating
the deposit format alone cannot establish that a recipient can recover
the opening from them.

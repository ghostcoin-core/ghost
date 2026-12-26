# Paying for a public commitment

The native client retains an unsigned payment and checks the actual
returned bytes before submitting them. This package follows
[coin preparation](../../../client/src/coin.rs),
[data funding](../../../client/src/data/funding.rs) and
[backup approval](../../../client/src/data/backup.rs) into
[CommitFunding](../../../client/src/funding.rs). The endpoint is the
hash returned by `verify`. Inclusion and subsequent settlement are
separate decisions in [confirmation.rs](../../../client/src/confirmation.rs).

## Payment rules

[FundingGas](FundingGas.lean) derives the price of a 446-byte payload
with `n` nonzero bytes as `1,784 + 12 × n`. The transaction adds 21,000
base gas, 200,000 execution gas and the selected account charge.

| Account scheme | Account gas | Minimum total | Maximum total |
| --- | ---: | ---: | ---: |
| 1 | 62,744 | 285,528 | 290,880 |
| 3 | 63,256 | 286,040 | 291,392 |
| 4 | 159,232 | 382,016 | 387,368 |

Every partial payload sum and gas addition fits a `u64`. For a `u128`
debit limit the checked multiplication, checked addition and final cap
test accept exactly when the mathematical total fits that limit.
[FundingDecision](FundingDecision.lean) proves the first error for
each rejected request, in order.

1. The supplied chain differs or the genesis hash is zero.
2. Incrementing the nonce would overflow.
3. The priority fee exceeds the fee cap.
4. The selected scheme is unsupported.
5. The total exceeds the limit or the arithmetic overflows.

`accepted` gives both directions of the success condition. `exactFields`
pins the retained terms, nine transaction fields and total debit.
`affordable` derives the exact maximum fee cap after reserving the value.
`safeBounds` limits the charge for any actual price and gas usage at or
below the quoted caps. Changing only the debit limit preserves the
transaction when the new limit covers this total. Any smaller limit fails.

[FundingCallers](FundingCallers.lean) distinguishes the amount type,
which permits zero and caps at `2^96 - 1`, from new coin preparation,
which excludes zero. Data payments use the fixed 250,000,000,000,000,000
wei reserve even though the data note's amount is zero. The two entry
addresses differ. The checked paths require successful backup observations
and matching reconstructed public fields. Data checks return the exact
original payment, checking payment terms before recovery. For an optional
stored copy, length precedes parsing, then the fingerprint and opening
checks follow. The streaming path distinguishes a read failure from a
missing or different fingerprint. [Data return](../datareturn/README.md)
covers the separate file and EOF rules.

[FundingEnvelope](FundingEnvelope.lean) proves that a response over
9,902 bytes is rejected before calling the account verifier. Shorter
responses and those exactly at the limit use the supplied bytes, retained
chain and genesis. Errors propagate. `payment` characterizes success from
the original request through the returned hash, including exact sender,
scheme and transaction equality. A canonical supported payment has an
empty access list and fits in 9,810 bytes even allowing all six integers
16 bytes each and long RLP headers nine bytes each. The size theorem uses
the projected size of [the account encoder](../../../client/src/account.rs)
and the public widths of the selected scheme.

## Correspondence and replay

[project.py](project.py) stages only the relevant Rust fragments, pins
their combined digest and reuses the repository's locked `syn` parser.
[extract.rs](extract.rs) translates the guards, price expressions,
transaction fields and selected widths into `ExtractedFunding.lean`.
It matches the checked arithmetic chain, method calls, backup ordering,
account field layout and encoder operations against supported syntax.
Changes outside the selected fragments are outside this correspondence.

[driver.rs](driver.rs) compiles the actual payment methods, public
prepared-commit wrappers, checked data methods, amount constructor, RLP
encoder and decoder. It records 116 deterministic cases in
`ObservedFunding.lean`. [FundingReplay](FundingReplay.lean) and
[FundingExamples](FundingExamples.lean) check the 7 amount cases, 48
quotes and encoded lengths, 28 envelope outcomes and 33 data checks.
The cases include the highest representable total, separate addition
and multiplication overflows, individual field changes, and responses
at the size limit and one byte over. The driver checks the exact bytes
passed to the decoder and every retained transaction field.

[check.py](check.py) checks all 76 named results and their dependencies.
It requires the kernel to reject 22 false claims. Seven modified Rust
branches must change both the translation and compiled observations,
then fail the original Lean decision. Four additional structural changes
must fail extraction.

From the repository root, with the project Rust and Lean toolchains
and the locked parser dependencies available, run the following in a
fresh directory.

```sh
work="$(mktemp -d)"
python3 -B proofs/verification/funding/project.py "$work/funding"
python3 -B proofs/verification/funding/check.py "$work/funding"
```

## Limits

The proof trusts the staging and translation, standard integer, slice
and collection operations, and normal completion of allocations. Byte
strings model the stored bytes. Numeric theorems state the required
machine widths. Public key and signature lengths come from the account
module's width assertions. The general proof treats the account verifier
as a function of the exact bytes and network, with no claim about the
correctness of signatures, hashes, address recovery or RLP decoding.
The compiled comparisons replace cryptographic calls with fixed outcomes.
Draft creation and key recovery are checked at their source decisions
and supplied observations. No keys are created, signed with or recovered.
File reads, note opening, copy operations and reconstruction results are
external observations. The payment rules do not establish durable storage,
available funds, a current nonce, a sufficient base fee, scheme activation,
submission or inclusion.

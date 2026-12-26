# Intrinsic gas for public transactions

The active Ghost profile enables EIP-2, EIP-2028, EIP-2930 and EIP-3860.
[IntrinsicEntry](IntrinsicEntry.lean) connects ordinary account (`0x52`)
and binding (`0x57`) messages to [gas prepayment and settlement](../gasfees/README.md).

## Charge and limits

`Ghost.Intrinsic.fromLists` computes the amount from the decoded scheme,
destination, byte list and access tuples. It uses the shape from
[Schemes](../txgate/Schemes.lean). The following charges are additive.

| Component | Gas |
| --- | ---: |
| Call, including a commit destination | 21,000 |
| Creation instead of a call | 53,000 |
| Zero byte | 4 |
| Nonzero byte | 16 |
| Each started 32-byte word of creation code | 2 |
| Each access tuple, including repeats | 2,400 |
| Each storage key occurrence | 1,900 |
| Top-level coin or data commit | 200,000 |

| Scheme | Account extra | Binding extra |
| --- | ---: | ---: |
| `0x0001` | 62,744 | 21,024 |
| `0x0002` | 138,240 | 544 |
| `0x0003` | 63,256 | 21,536 |
| `0x0004` | 159,232 | 21,536 |

[IntrinsicAuth](IntrinsicAuth.lean) proves that both extras include
16 gas per byte of the two-byte scheme and public key. Only the account
extra includes signature bytes and the verification tariff. This table
prices known shapes without deciding which schemes a block accepts.

[IntrinsicCounts](IntrinsicCounts.lean) proves the byte and key loops.
[IntrinsicArithmetic](IntrinsicArithmetic.lean) proves exact word
rounding through `2^64 − 1`, the checked multiplications and the overflow
returns. The Go access-list additions use unsigned arithmetic directly.
`machine` retains their modular result. [IntrinsicBudget](IntrinsicBudget.lean)
derives the ordinary sum under an explicit sufficient bound. For
`p = data bytes + 20 × tuples + 32 × keys`, the total is at most
`120 × p + 412232`. If this fits in a 64-bit word, so do the intermediate
charges and the counters on the 64-bit Go target. Both pool byte limits
suffice when the encoded length covers `p`. The proof does not assume a
pool limit is a consensus rule.

For calls and creations, a short gas limit leaves the working purchase
in place. The two commit destinations check their intrinsic gas before
purchase. Once sufficient gas has been deducted, creation code longer
than 49,152 bytes is refused. These descriptions assume other checks
pass where reached. A rejected transition produces no receipt.

`Ghost.Intrinsic.receipt` proves that the computed measure bounds gross
gas and at least four fifths of it is charged after refunds. It also
preserves cumulative receipt gas plus the remaining block pool. Its
premises include fee eligibility and a VM returning at most the gas
passed to it.

## Reproduction

From the repository root, use the [verification environment](../README.md)
and a local [pinned node](../../../webapp/test/e2e/NODE_COMMIT).

```sh
work=$(mktemp -d)
python3 -B proofs/verification/intrinsic/project.py /path/to/ghost-node "$work/intrinsic"
python3 -B proofs/verification/intrinsic/check.py "$work/intrinsic"
```

[project.py](project.py) checks 17 source digests and regenerates
[IntrinsicRules](IntrinsicRules.lean) through a [Go AST projection](project.go).
It checks 16 temporary source edits and compares the [compiled overlay](record_test.go)
output to [IntrinsicObserved](IntrinsicObserved.lean) byte for byte.
[check.py](check.py) builds the six imported modules and checks 50 named
results under the repository's axiom policy. It also requires 12 false
claims to fail and verifies that changing Go word rounding breaks the
actual arithmetic proof.

The [replay](IntrinsicReplay.lean) compares 20 signed account transitions
and five binding transitions on in-memory state. The binding fixtures
start at message conversion after the assumed root checks. They exercise
the gas path without creating a public root. The overlay captures gas,
balance and pool at StateDB preparation or at rejection. Successful
fixtures run no further charged instructions. Additional observations
cover 12 word boundaries, seven scheme inputs and 12 synthetic message
extras near the unsigned limit. The length-only tariff fixtures use
synthetic bytes.

The Go-to-Lean mapping, toolchains, active profile and initial protocol
variables, transaction decoding, state and VM behavior remain trusted.
The proof excludes authorization, general code execution, root validity,
block admission and persistence.

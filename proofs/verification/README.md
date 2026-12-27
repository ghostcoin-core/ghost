# Ordinary reveal checks

See the [verification coverage matrix](../../docs/verification-coverage.md)
for the complete claim-by-claim and entry-point proof index across all
verification packages.

## One-command full release verification

To reproduce every Lean 4.24.0 verification suite, the coverage and
zero-sorry matrix audit, and the production root-key digest and CI-gate
checks from the repository root, install Lean 4.24.0, Rust 1.99.1, Python 3,
Node.js, Git, jq and the exact Go release named by the pinned node's
`toolchain` directive in `go.mod`. Put that Go binary first on `PATH`.
The script checks the local compiler before the first proof and disables
automatic Go toolchain downloads. Run

```sh
scripts/verify-release.sh
```

On a clean Git checkout the script exports the starting commit into a
temporary directory before reading either pin. The summary identifies
that snapshot even if the original checkout changes during verification.
An uncommitted or unpacked source tree is checked in place and labeled
separately. The offline run copies the supplied library inputs once for
both the opening and root-key checks.

Online mode fetches the pinned `ghost-node` revision
([NODE_COMMIT](../../webapp/test/e2e/NODE_COMMIT)) and pinned proof-library
revision (`python3 -B proofs/verification/stage-opening.py --revision`) once
into an isolated temporary directory, then executes all nine verification
stages:

1. `scripts/check-reveal-conservation.sh`
2. `scripts/check-spend-once.sh --openings`
3. `scripts/check-ledger.sh`
4. `scripts/check-protocol.sh`
5. `scripts/check-security.sh`
6. `scripts/check-circuits.sh`
7. `scripts/check-codeproofs.sh`
8. `python3 -B proofs/verification/check-coverage.py`
9. Production root-key digest cross-checks (`proofs/keys/`, `proofs/src/ffi.rs`,
   the pinned proof library, and the pinned `ghost-node` binary constants) plus
   `scripts/check-production-root-keys-job.sh`.

To run completely offline against local copies of the pinned `ghost-node`
git repository and the pinned `proofs/` directory (with `CARGO_NET_OFFLINE=true`
and `GOPROXY=off`, using pre-populated local Cargo and Go module caches):

```sh
scripts/verify-release.sh /path/to/ghost-node /path/to/pinned/proofs
```

## Verification packages

The [transaction gate proof](txgate/README.md) covers admitted transaction
types, quantum-safe signature schemes, rescue sunset, and precompiles `0x51`,
`0x61` and `0x62`. The [transaction pool proof](txpool/README.md) checks
subpool routing, capacity and eviction bounds, marker anti-squatting and
public-root admission. The [RandomX proof](randomx/README.md) checks key-block
scheduling, cache residency and header seal validation. The
[P2P and RPC proof](p2p/README.md) checks the hybrid quantum-safe handshake,
discovery amplification bounds, peer banning and public RPC limits. The
[miner and sync proof](miner/README.md) checks candidate rollback parity,
snap-sync pivot boundaries and release checkpoint guards. The
[PIR protocol proof](pir/README.md) checks snapshot retention, bounded server
work and query-shape index independence. The
[client cryptography proof](clientcrypto/README.md) checks domain-tag
disjointness, 24-word key encoding and fixed 380-byte note framing. The
[FFI boundary proof](ffibounds/README.md) checks untrusted decode ceilings,
fail-closed panic mapping and release build-tag gates. The
[cryptographic reduction suite](security/README.md) mechanizes the concrete
game-hopping security bounds (`S1`–`S6`, `S6r`, `A1`–`A2`, `B0a`–`B3`, `Z1`–`Z2`
and `R1`–`R4`) in exact rational arithmetic. The
[STARK math and security-gate suite](starkmath/README.md) checks BabyBear
primality and degree-8 extension algebra, DEEP quotient and arity-2 FRI folding
identities, the standalone 128/64 proven security gate, and the five-obligation
recursive bundle gate. The
[code-level Rust, evaluator, and Go extraction suite](codeproofs/README.md)
mechanically translates pinned production Rust (`syn`) and Go (`go/parser`)
functions into Lean, bridges Plonky3's degree-8 BabyBear out-of-domain
evaluator to symbolic AIR evaluation, and differentially checks every extracted
function against live compiled Rust, Plonky3, and Go execution. The
[full-circuit symbolic AIR suite](circuits/README.md) exports and verifies the
complete full-height constraint systems of all seven Keccak statement AIRs
(unified `L1`–`L7` soundness and constructive `C1` completeness), Poseidon2
width-24 recursive layers, and ML-DSA-44 verification tables.

The [amount encoding proof](units/README.md) connects the payment a user
enters to its displayed value and the 32-byte commit and reveal fields.
The [claim and payout proof](claim/README.md) connects the wallet choices,
fee ceiling and change holder to the retained opening. It also checks
the scope of the three-word browser save check.

The [node update proof](updates/README.md) covers authority continuity,
offline release approval, operator choice and interrupted installs under
the numbered policy.

The [registered payment proof](registry/README.md) links each binding
transaction to its own public root entry and to the registered key at
the point of use.

The [signature hint proof](hint/README.md) checks the signed rounding
and bit packing used for public transaction signatures.
The [matrix expansion proof](expand/README.md) checks which coefficients
are selected, their order and the behavior of the generated padding.
The [signed group proof](signed/README.md) checks the signature inputs,
key identity bytes and the ordered count through four layers.
The [block payment proof](payment/README.md) follows each registered
key and transaction hash from the selected block to its signature input.

For policy reveals, the [escrow ledger proof](policy/README.md) covers
the locked amount, cancellations, payments, action debits, forfeiture
and storage across reloads.
The [Guard execution proof](guard/README.md) follows the frozen program
through the two deadlines and the final payout or recommit.
The [Guard gas proof](meter/README.md) checks what each path forwards
to the native call and what remains after it returns.

The [bundle fee check](bundle/README.md) covers the gas reservation,
the two fee windows, skipped entries and the difference between local
selection and historical replay.
The [group receipt proof](bundlelink/README.md) connects the same
ordered inputs to the proof, successful payments, change and fees.
The [wallet fee proof](quotes/README.md) checks when a finished reveal
remains covered and compares the browser and native client with the node.

The [aggregation proof](layers/README.md) checks order, counts and
padding through batches, roots and the final shrink.

The [recursive bit proof](bits/README.md) checks that asking for even one
bit still fixes the full input and that recombining the requested bits
returns the exact low part.

[Amount conservation](#what-an-ordinary-coin-reveal-can-pay) and
[one use per marker](#one-successful-use-per-marker-on-a-branch) address
different properties of the same spend. The [opening check](openings.md)
connects those results to the original bearer input, its successor and
the different effects of release and revocation. The [journal
check](journal.md) tracks the marker and event through an error or retry.
The [inclusion check](inclusion.md) pairs the outcome with the actual
transaction under the two roots in a selected block header.
The [balance proof](funds.md) tracks the debit at deposit, the payouts,
the fees and the change through the retained calls. The [deposit
examples](deposits.md) link the signed inputs to the full member paths.
The [frontier proof](frontier.md) follows each retained location across
later appends, including a rollover to a new tree.
The [data holding proof](holding/README.md) checks the request, the
two selected roots, the answer deadline and single use of a challenge.

The [private restore arithmetic proof](restore/README.md) checks the
query sums, division, rounding and machine widths at maximum grid size.
The [restore admission proof](quota/README.md) bounds the lookups needed
to decide whether to build a snapshot, independently of chain height.
The [lookup proof](lookup/README.md) checks the first match, absence
and all later copies, and gives the witness cost per tag.

The [issuance proof](emission/README.md) checks the reward schedule and
its cumulative bounds on both published chains.
The [supply equation](chain/README.md) combines those rewards with
public, private and escrow balances across retained blocks.
The [outstanding value proof](stock/README.md) separates live coin amounts
from data reserves on those same histories.
The [data recovery proof](datareturn/README.md) checks the file and
the reported release or revocation against the selected history.
The [header arithmetic proof](clock/README.md) checks the timestamp
window, difficulty schedule and accumulation of work in the client.
The [branch selection proof](best/README.md) checks which confirmations
survive when a different branch has more work.
The [header range proof](range/README.md) checks how the client binds a
header and its work to one position in a supplied range commitment.
The [commit approval proof](consent/README.md) checks the spending ceiling,
the signed fields and the response to a lost submission reply.
The [public payment checks](witness/README.md) connect checkpoint age,
recent work and the two public block sources to the selected branch.

## What an ordinary coin reveal can pay

The [exact range proof](amounts/README.md) also checks the reverse direction.
Every balanced split within the 96-bit bound has a witness to the
projected amount constraints, including the carry and byte conditions.

The amount rules in an ordinary v2 reveal conserve value. For every trace
satisfying the checked arithmetic conditions, the following equality holds
over ordinary nonnegative integers, in wei.

```text
input = payout + remainder + fee
```

Each amount is less than 2^96. For any sequence in which the next input
amount equals the prior remainder, the total paid plus the total fees
and the final remainder equal the initial balance. A sequence starting
at zero cannot pay anything. These statements include zero amounts and
the maximum encodable value.

### Reproduce the result

Use Rust 1.99.1 and [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0)
on the command path. From the repository root run

```sh
scripts/check-reveal-conservation.sh
```

The script uses a fresh build directory and the locked Rust dependencies.
It checks that the named Rust test actually ran. Then Lean checks the
three files in order. The script requires all three conclusions to report
only the listed standard Lean axioms. No other Lean package is needed.

The `reveal-conservation` job runs this check on proposed changes and on
the main branch. The Rust library tests also check the evaluator projection
with the parallel feature.

### From the evaluator to the theorem

1. [The Rust test](../src/air/amount_check.rs) runs the symbolic evaluator
   obtained from `Statement::CoinRevealV2.air()`. It reads the actual
   periodic columns, checks the layout and compares the syntax of the
   relevant assertions. The selected trace has 2,048 rows, 3,890 columns
   and 655 public values.
2. It translates the six first-row balance equalities to
   [RevealEquations.lean](RevealEquations.lean) and compares the result
   byte for byte. Only addition, multiplication, field constants, current
   cells and public values are allowed within a side. Reducing each
   whole side modulo the field order preserves its field value.
3. [FieldLaw.lean](FieldLaw.lean) proves the zero product property for
   that order. The range checks run in the Lean kernel.
4. [Conservation.lean](Conservation.lean) proves `Ghost.conservation`,
   `Ghost.sequenceConservation` and `Ghost.emptyCannotPay`. It derives
   byte and carry bounds from the bit equations. Both sides of each
   limb equality are at most 196,607. Hence the equality is exact before
   modular reduction. Combining the six equalities cancels the five
   internal carries. The initial and final carry are zero.

The theorem reads the private words from the amount bytes of rows 120
and 984, and the public payout and fee at offsets 163 and 195. Rows and
offsets start at zero. Its `Satisfies` premise uses canonical field values
and public bytes. The test checks the corresponding bit and high-byte
conditions, selected byte-to-limb ties, transition equalities and
carry restrictions. The transition and first-row gates use their usual
meaning on a satisfying trace. The Rust test and this interpretation of
the side conditions are part of the trusted link. The six equations
themselves are generated from the assertions.

### Limits

The proof starts from the stated trace conditions. It does not establish
that an accepted cryptographic proof has a corresponding trace, that
the input coin belongs to the holder, or that the chain accepted the
right transaction. It does not prove the hash computation, the binding
of the private words to a particular commitment, or that the same
balance cannot be spent on two branches. Matching consecutive balances
is an explicit premise of the sequence result. The Rust compiler,
symbolic builder, extraction code and Lean kernel are trusted. No
conclusion about other transaction types or a running binary follows
from this check alone.

## Amounts across versions and policy openings

The same accounting rule can be checked on four evaluator layouts.
[The extraction test](project-amounts.rs) checks the amount bit columns,
byte selectors, high zeros, limb ties, transition equalities, carry bits
and six balance equations in each. For the policy form it additionally
checks six first-row zero constraints on the change amount.

| Layout | Input row | Change row | Payout offset | Fee offset |
| --- | --- | --- | --- | --- |
| Historical salted coin | 48 | 912 | 163 | 195 |
| Ordinary v2 | 120 | 984 | 163 | 195 |
| Scale arithmetic | 120 | 984 | 163 | 195 |
| Policy | 96 | 960 | 143 | 175 |

[The extracted coordinates](AmountProfiles.lean) must agree between the
client source and the proof library linked by the pinned node. The scale
row describes the underlying reveal evaluator. It makes no statement
about the aggregation circuit or its verifier.

[The mapping](MappedCells.lean) changes just the positions used for
accounting. [The byte proof](MappedWords.lean) preserves both private
amounts and both public amounts. [The normalization](ProfileRows.lean)
checks the six limb equations at the mapped cells. This lets the original
ordinary theorem establish [all four balances](ProfileBalance.lean),
including the strict 96-bit range of every amount. For a policy,
[zero change](EmptyPolicy.lean) forces the input to equal exactly the
locked value plus the fee.

[The sequence proof](ProfileTrail.lean) lets the next step use the
previous change across layouts. It proves the initial balance equals all
payouts, all fees and the last change combined. No positive payout can
follow a policy step or a fee that consumed the full input on that line
of descent. The policy's separate locked balance can still be settled.
[Small arithmetic examples](ProfileExamples.lean) establish that the
projected premises can hold with both payout and change positive,
and that a historical row can fund a policy row.

Run `scripts/check-spend-once.sh --openings` to regenerate the tables,
check all four layouts and require rejection of the wrong payout offset
and of nonzero policy change in the example. These results assume
satisfaction of the projected constraints. They do not imply membership,
ownership, cryptographic soundness or that a particular version is active.

## Which rule an ordinary payment must open

For an ordinary v2 payment, a nonempty committed rule cannot be
silently treated as an empty one. [The authorization proof](RuleAuthority.lean)
starts with a particular funded coin. It uses the same opening and
binding assumptions as the [membership proof](Identity.lean).

- With the switch off, all 32 rule bytes **used in the fingerprint**
  are zero. The proof does not require an unused internal digest to be zero.
- With the switch on, the effective rule equals the digest of the opened
  policy fields. Its designated override field must equal the digest of
  the override input. At least one byte of that field must be nonzero.
- If the funded rule is nonempty and its designated field is all zeros,
  ordinary spending is excluded under those assumptions. A policy spend
  is a different statement and follows its own settlement rules.

[The evaluator check](project-rule.rs) reads the two message formats,
selector positions, carry transitions, byte equations and digest ties
in both ordinary and scale layouts. [RuleCells](RuleCells.lean) states
the selected constraints in natural numbers with field reduction.
[RuleSelection](RuleSelection.lean), [RuleRange](RuleRange.lean) and
[RuleMatch](RuleMatch.lean) derive the case split, bound the designated
bytes, unpack the digest limbs and rule out an all-zero designation.

Run `scripts/check-spend-once.sh --openings` for both source revisions.
The check also runs all evaluator constraints on two synthetic traces.
[RuleCases](RuleCases.lean) uses just the relevant extracted cells and
the two computed digests in each trace. It checks both switch settings.
The general result assumes correct digest evaluation and binding for the
specific openings and policy messages compared. It does not establish
hash security, proof-system soundness or knowledge of a real secret.

## Which statement the verifier received

The [root input proof](rootwire/README.md) covers the two aggregate
paths, from the node's ordered inputs to the proof library's decoder.

`FrameBinding.lean` connects the node's ordinary argument bytes to the
message used for the proof's final binding digest. The `--openings`
check above runs this proof with the other statement checks.

- `readBack`, `framed` and `exactBytes` use the actual extracted widths,
  headers and tag lengths. For both coin versions, data release and
  revocation, holding, policy reveal, action and preimage statements,
  a well-shaped packet survives encoding and decoding unchanged. Two
  such packets have the same tagged message exactly when they have the
  same parameter bytes and ordered adapter bytes. All fields participate,
  including the change note, which is in different positions on the two
  sides. The result is about bytes before hashing.
- `paymentRoute`, `holdingRoute`, `publishRoute` and `withdrawRoute`
  establish that correspondence byte by byte for the current ordinary
  paths in `NodeWire.lean`. The network input includes the chain,
  version and domain. The data node codes 1 and 2 become statement
  purposes 2 and 3. Release and revocation share a tag and size but
  always have different messages.
- `intentBound` combines these routes with the projected binding rows.
  Given successful evaluations and the assumption that the two messages
  under consideration agree if their digests agree, the same binding
  fixes the intent and the entire verifier input described here. This
  excludes proof bytes and unrelated envelope metadata.

`project-frames.rs` checks the terminal binding block, public positions,
constants and reported widths for all seven statement types in both
proof libraries. It runs the pinned Rust decoders and real public-value
builders on five patterns per intent, including the two digits of each
byte's index. It also checks all 256 data purpose codes. These are
implementation checks. The four paths outside the ordinary node routes
have the generic Lean framing proof and these checks only. The byte model
allows arbitrary natural values at each position. It does not prove
transaction acceptance, the complete evaluator, collision resistance,
or proof-system soundness. Zero-filled examples witness shape only.

## One successful use per marker on a branch

A payout and a transfer can compete for the same coin marker. A data
release and revocation use the same data marker. In either case, only
one can succeed in a single retained history. The coin and data accounts
are distinct, so a coin marker and a data marker with identical bytes can
both be used.

This is a [separate proof](SpendOnce.lean) from amount conservation. For
a fixed account and marker, let `used` equal 1 when its storage word is
nonzero and 0 otherwise. The main bound, `Ghost.Spend.recordedOnce`, is

```text
used at the start + number of successful uses in this history ≤ 1
```

It holds for every finite history of the modeled events, including other
commits, refusals and reverted transactions. There is no limit on the
number of events or the choice of the 256-bit markers. The guard is
checked again at the update itself. In the ordinary marker model,
`accounting` gives equality with the final value of `used`.
`spendOnce`, `alreadyUsed` and `consumed` rule out duplicates, reuse of
a preexisting marker and a second use after any winning prefix.
`releaseExcludesRevoke` covers both orderings. `firstWins` checks that
a fresh nonzero marker actually works when all other checks succeed.
`separateAccounts` checks independence of the two kinds.

[Mixed histories](mixed/README.md) combine ordinary coin and policy
reveals with applied bundle entries. The two data purposes share their
own limit. A retained policy action can consume a nonce even if the
contract call fails.

### Reproduce the marker proof

Use Lean 4.24.0, Go, Python 3 and Git. From the repository
root run

```sh
scripts/check-spend-once.sh
```

The script fetches the public node revision in
[NODE_COMMIT](../../webapp/test/e2e/NODE_COMMIT). To work offline, pass
the root of that node source tree as the only argument. In both modes the script checks
the project’s revision pin and the selected source file digests. It parses node
source as data and does not build or start a node. It also compares the current envelope and gas constants byte for byte with
the pinned node's RP-24 fixture. The historical worksheet is checked with
its original inputs. Run `scripts/ci-gate.sh required-files` to repeat
the specification, reference-vector, consensus and genesis checks.
The `reveal-conservation` job checks these results and the extended
[opening proof](openings.md).

### Exercise the verifier interfaces

Run each suite from the repository root.

```sh
scripts/check-proof-interfaces.sh markers
scripts/check-proof-interfaces.sh roots
```

The first command enables a test-only witness builder and exercises
absence, ordering, content binding, salts, holding and challenge handling.
The second runs the two linked root and shrink tests with the default
features. Each suite has an expected number of passing cases. A missing
feature or a filter that silently selects zero cases fails the check.
These are execution examples, separate from the Lean theorems.

### How the marker rules reach Lean

1. [The projection](project-spend.go) checks the syntax of the ordinary
   coin and data entry points, the two accepted data purposes and the
   calls to `IsSpent` and `MarkSpent`. The successful paths must mark
   the checked kind and marker. The call sites must revert and return
   an error on failure.
2. It checks the storage lookup, account selection, zero-marker refusal,
   second spent check and write. It extracts the two account addresses,
   the action routing, the comparisons and the word written. All four
   files are pinned in full so a change to unmodeled statements also
   requires a review.
3. The script compares the result byte for byte with
   [MarkerStep.lean](MarkerStep.lean) and compiles the generated file
   and theorem in a fresh directory. It checks the axiom list of every
   conclusion. The projection is a small, revision-specific translation.
   It relies on the review of the pinned statements, Go syntax tools,
   translation code and Lean kernel.

[Storage preservation](writes/README.md) checks how tree records,
totals, escrow, nested calls and the key registries affect a watched
marker. It separates ordinary account writes from metadata on a shared
account and makes the remaining physical separation premise explicit.

### What the marker proof assumes

The storage read must see preceding transactions on the selected branch.
A retained success must follow the projected guard and write. A refused
or reverted transaction has no retained success. The simple model tracks
only marker flags. The more general `Recorded` relation allows changes
to every other slot, including the tree metadata. It requires that
other writes and intervening operations cannot clear a nonzero value
at the slot being tracked. This includes later writes by the indexed set.
That storage property and transaction atomicity are assumptions.

This base result is about the same marker. It does not establish that every
possible proof about a particular input has that marker. It does not
verify the proof system, the full node, the policy or bundle paths, or
the choice of branch. A reorganization can replace a winning history
with one in which the other action wins.

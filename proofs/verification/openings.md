# One retained use of an opening

Two people can know the same bearer secret. Can one claim the coin and
the other pay someone with the original coin? For the ordinary v2 path,
at most one of those uses can succeed on one selected history, subject
to the assumptions below. A spend of the resulting change uses a new
opening. For a data opening, release and revocation compete for the same
right. A holding check leaves that right in place.

[The branch proof](branches.md) follows the same input through a
replacement of the accepted history. It also bounds the reads made by
a successful indexed root check. The [journal proof](journal.md)
follows errors, nested rollback, retained uses and their receipts.
[Receipt inclusion](inclusion.md) pairs the transaction and receipt at
the same position and connects their outcome to the retained history.
The [balance proof](funds.md) follows the deposit through successive
withdrawals and reconciles the journal with the private reserve.
The [retry proof](retry/README.md) follows a single payment through
changed fees, resubmissions and replacement blocks.

## Run the check

Use Lean 4.24.0, Rust 1.99.1, Go, Node.js 24, Git, Bash and Python 3.
From the project root run

```sh
scripts/check-spend-once.sh --openings
```

The script reads the node revision from
[NODE_COMMIT](../../webapp/test/e2e/NODE_COMMIT) and checks the node's
library revision in its verifier manifest and lockfile. For a local run
with the locked Rust dependencies already cached, pass the node tree and
the `proofs` directory of the exact library it selects.

```sh
CARGO_NET_OFFLINE=true scripts/check-spend-once.sh --openings \
  "$NODE_SOURCE" "$LIBRARY_SOURCE/proofs"
```

The selected node is `1ac94a78ae381375f3a4de465c3212c00364fb06`.
Its verifier uses `88bb0c23f3ed753f556e16f56c5acee829457a09`. The
current crate is checked separately. Identical projections are required
for these statements. This does not imply identical binaries or identity
of other features. Changing a pin requires reviewing the sources and the
translation.

The check uses fresh temporary directories. It does not run a node,
change production dependencies or add work to a transaction. A change
to the source digests, generated layouts, selected assertions, expected
test cases or required Lean conclusions fails the check. A negative
control changes one marker byte to read from the tree root after the
digest checks. Lean must reject the changed route.

## What the proof follows

1. [The Rust check](project-opening.rs) reads the statement schedules,
   expanded hash blocks, periodic selectors and symbolic constraints.
   It checks the byte sources, transition equalities, digest limbs,
   continuation boundaries and public destinations. It also checks
   the two borrow chains of a data holding. The generated
   [layout](OpeningLayout.lean) identifies the rows and columns used.
2. [The Go check](project-wire.go) parses the pinned node as data. It
   checks the ordinary decoder, verifier arguments, public receipt fields
   and update order. [The ledger checks](project-ledger.go) cover the
   selected amount, tree, marker and index operations. The projections
   are [NodeWire](NodeWire.lean) and [MarkerStep](MarkerStep.lean).
   The test in [the staged crates](stage-opening.py) calls the actual
   Rust decoders and binding constructors. It recovers individual byte
   routes and checks them under simultaneous changes with all 256 byte
   values. This extraction is tested and reviewed. It is not a proof
   of a compiler or a complete formalization of Go or Rust.
3. [Opening](Opening.lean) reads the 178-byte private body from the
   fingerprint rows. The 80 bytes used for the marker include both
   32-byte fields and the 16-byte salt. They cross a block boundary.
   `sameBytes` derives their equality at the marker row. `verifiedMarker`
   derives every public marker byte given the evaluated digest.
   [Wire](Wire.lean) checks each index in the composed routes and
   `connectMarker` connects those bytes to the node's 256-bit word.
4. [Retained](Retained.lean) uses the chain ID, genesis domain, kind,
   private body and value to identify an input. The kind selects a
   versioned plan and a storage account. `charged` computes the slot
   from the two independent views. `recorded` and `coverage` connect
   every retained use to the marker history. The list of winners is
   computed by replay.

```text
initial occupancy of the opening's slot + retained uses of that opening ≤ 1
```

This is `onePerOpening`. The proof works for any finite history and any
deterministic digest satisfying the specified evaluations. It requires
no assumption that distinct openings have different markers. A collision
could still prevent a legitimate use. The stronger claim
`onePerCommitment` in [Identity](Identity.lean) assumes binding on the
two actual pairs of fingerprint and commitment inputs being compared.
It also requires a canonical value, a common kind and the same network.

## Can the marker index miss an entry?

[Ordered marker links](links/README.md) prove that the sentinel walk
covers every record in strict key order and closes at the sentinel.
The opening check validates the model and the saved coin and data rows.
The ledger check regenerates those rows from the selected node.

### Can two witnesses disagree about the same gap?

For a positive 256-bit marker and an index constructed by the modeled
history, [the gap theorem](gaps/UniqueNeighbor.lean) proves that an unused
marker has exactly one possible predecessor and one set of interval
witness bytes and flags. A used marker has none. A zero successor is
the end of the list. Equality with either nonzero endpoint fails.

[The column proof](gaps/ByteSubtract.lean) derives the borrow propagation
in both directions. [The interval proof](gaps/OpenGap.lean) constructs
the witness and forces every accepted column to agree with it. The check
calls each Rust library's subtraction function with all 131,072 single
byte inputs including the incoming borrow. Lean also compares the result
and every borrow bit for [44 full pairs](gaps/BorrowRows.lean).

The uniqueness claim covers the two differences, their borrow bits and
the end flag. It assumes the right authenticated index and the projected
row equations. It does not imply uniqueness of an entire proof, verify a
hash, or prove correspondence of every compiled Rust execution.

## What changes hands

| Question | Checked result | Additional premise |
| --- | --- | --- |
| Can claim and payout both win? | `claimExcludesPayout` excludes both orders. | Every retained use in the modeled history passes the statement checks. |
| What can leave a coin? | [Accounting](Accounting.lean) proves the payout, fee and remainder exhaust the input. `oneInputBudget` counts gross uses of one input. | The verifier supplies a satisfying arithmetic trace. |
| Is the next coin the actual change? | [Leaf](Leaf.lean), [Membership](Membership.lean) and [Change](Change.lean) derive the commitment and reconstruct 32 levels. `consumesChange` identifies the full successor. `changeBudget` sums arbitrarily many linked steps. | Authenticate the receipt, position, tree number and later root. The compared messages must bind. |
| Can fees or reserves be counted twice? | `feeSplit` and `sharedBalance` reconcile the modeled lock and release operations. The same hidden pool backs ordinary coin and data movements. | Correct fee inputs, available balances, successful storage and credits. This is a local ledger invariant. It excludes issuance and other transaction classes. |
| What did the proof authorize? | [Binding](Binding.lean) derives the verifier's statement digest. Equal bindings imply equality of the selected fields, including the network, party, amounts and roots. | The binding hash evaluates correctly and binds these two messages. The C verifier constructs its own binding. |
| What does a data receipt establish? | [Content](Content.lean) ties the 32-byte fingerprint to the data opening, checks the empty reveal rule and proves `revokeRulesOutRelease`. A stored marker by itself has no purpose or party. | Use the authenticated log and statement. A holder still checks the actual content against the fingerprint. |
| Is a holding current? | [Interval](Interval.lean) recovers strict byte order. [Index](Index.lean) proves agreement of the direct flag with membership and the unique vacancy interval after the modeled insertions. [Holding](Holding.lean) connects a 40-level interval proof and excludes a current holding after a retained use. | A trusted current marker root, authenticated lookup, valid store and index writes, and binding on the compared paths. The caller supplies a fresh challenge and its own identity. |

## Evidence from successful cases

[Seven synthetic envelopes](node-cases.txt) come from the ordinary and
data alternatives in node test revision
`92f9e2528528fb0c62daecf35be2525644acd4d6`. This revision adds the
fixture harness. The proof still checks the production sources at the
pin above. Each line gives a case name, the network, the 191 bytes
before the proof field and the bytes after the padded proof. The
omitted proof bytes have no route into the projected public fields.

[The example exporter](project-cases.rs) rebuilds the synthetic
assignments, runs the full constraint checker over their traces and
exports the observed cells for the Lean examples. A same-value opening
with a changed private byte and unchanged marker must fail the checked
constructor's tree test. Both libraries must agree byte for byte.
No wallet secrets or live inputs belong in these examples.

[Sample](Sample.lean), [Examples](Examples.lean),
[Outcomes](Outcomes.lean) and [BoundCases](BoundCases.lean) check the
public bytes, competing actions, both change spends and the two data
purposes. `positiveSpend` exhibits one satisfying trace with positive
payout, change and fee. `allReachable` uses a finite table of observed
marker outputs to witness the hypotheses. This table is used only for
the examples. The general theorem does not depend on those examples.
The [deposit checks](deposits.md) give a joint witness for the
member paths, bindings, linked payments and their original deposits.

The independent node tests exercise the complete proof bytes and
receipts under simulated block seals. To regenerate them in a checkout
of the test revision run

```sh
bash build/check-verifier-fixtures.sh statements
bash build/check-verifier-fixtures.sh holding
```

## Trust boundary

- The proof system must supply traces satisfying the projected
  equations. Hash evaluations, security of the primitives and proof
  system soundness are outside this check.
- The selected branch must include each modeled success, with the
  correct inputs and effects. The [journal proof](journal.md) derives
  rollback and marker persistence for its checked ordinary call model.
  Other paths must preserve the watched keys. Physical key isolation,
  coherent reads, atomic persistence, truthful history and correct
  execution of the compiled program remain assumptions.
- The caller authenticates the chain and relevant roots. A holding
  verified against an old root says nothing about current availability.
  The pinned node checks the proof only. Challenge issuance, single use
  and expiry remain the verifier's responsibility.
- These are ordinary v2 coin and salted data statements. The data
  envelope has protocol version 1. The result does not cover legacy
  coin statements, separately dispatched policy or bundle execution,
  the choice of canonical branch, finality, liveness or wall-clock time.
- The source checks, trusted toolchains and Lean kernel are part of the
  evidence. [The runner](check-openings.py) checks the listed results
  in fresh builds. Its only allowed logical axioms are `propext`,
  `Quot.sound` and `Classical.choice`.

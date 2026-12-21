# Which decision does this block contain?

A receipt records a payment, a release or a revocation. Its stored
transaction hash and position are database metadata. A verifier with
an authenticated block header needs two proofs at the **same index**,
one under the transaction root and one under the receipt root.

This is a verification model and an offline check. It adds no work to
a payment. Run `scripts/check-spend-once.sh --openings` as in
[the opening guide](openings.md).

## Result for a selected block

[Position](Position.lean) checks the unsigned 64-bit index encoding.
Zero uses a special key. No two indices have the same nibble path.
[TrieWalk](TrieWalk.lean) checks each fetched node against the requested
digest before continuing. For any deterministic decoder, `uniqueWalk`
gives the same list of visited nodes and the same result for two accepted
paths under the same root and key, assuming binding for the two paths.
In particular, a proof of absence and a proof of presence cannot both
succeed. A missing proof node returns a separate failure.

[Included](Included.lean) forms the typed transaction from the packet
and the receipt from the execution fields. The gas bounds guarantee
four bytes for the cumulative gas even when preceding transactions
consumed gas. Two ordinary reveals together exceed the current block
limit. Other transaction types can still share the block.

- `samePair` fixes the full transaction bytes and the ordinary outcome
  under the two roots at one index.
- `sameCharge` also fixes the spent slot, payout field, recipient and
  fee. The result uses the existing connection from the actual statement
  to the physical marker.

## Result for a selected history

[Presentation](Presentation.lean) requires a locally executed pair
recorded in the [journal](journal.md) and included under the selected
header at that index. A presented pair may use different proof lists.
The verifier must check both paths and the ordinary statement.

`witnessedOnce` proves that the observed marker was free at the start
of this execution history, was charged exactly once, and is occupied
at its end. `samePresentedInput` allows two different selected blocks
and positions on that history. Receipts accepted for the same opening
have the same transaction hash and outcome. With binding on the two
typed transaction byte strings, `samePresentedBytes` also gives the same
transaction bytes. A second copy of a proof does not imply a second
payment.

The premises include correct local execution and recording, a coherent
history with the right headers, statement soundness and binding on the
specific hash inputs. These results cannot establish that an arbitrary
header is canonical, remains selected, or came from a valid execution.

## When a confirmation can be shown

[Payment rechecks](display/README.md) connect a successful ordinary reveal
to the current block. A replacement requires fresh evidence, even if the
same block height or the same coin appears again.

## Work per proof

[The decoder](TrieDecode.lean) handles byte strings, lists, short
nodes and branches. It accepts absent children and hash references.
Embedded children are intentionally outside this subset. Empty proof
lists, missing referenced nodes and extra nodes after the result
are rejected. Each accepted descent must consume at least one nibble.

The index takes at most nine bytes including its prefix. Two nibbles
per byte and the terminator give at most 19 path elements. The root
and the descending steps give at most **20 fetched nodes per proof**,
or **40 across both paths**, independent of the block height. This
bounds the number of serialized nodes consumed by an accepted proof
in this model. It does not bound response sizes or elapsed time. The
full transaction contains a large proof payload. Syncing headers,
finding the block and building a proof are separate costs.

## How to check the correspondence

[The Go projection](project-trie.go) checks the selected node's
transaction encoding, transaction hash, receipt and transaction
indexing, trie path selection and header gas checks. The generated
[integer widths and gas limit](PositionStep.lean) must match the
checked-in projection. Lean checks the model. Source checks and
node tests provide evidence of correspondence. There is no verified
translation of the whole Go parser or storage engine.

In node test revision
`5f1f6aca25e60049b266b9643baf62b7eb14e659` run

```sh
bash build/check-verifier-fixtures.sh holding
```

`TestRealProofDataInclusion` executes a release between signed transfers
at zero-based index 2, then a revocation at index 17 of a 19-transaction
block. Its receipt path shares a branch with the adjacent transfers.
The node helper rebuilds both tries, checks the digest of each fetched
node and verifies the two paths for each of the three positions against
the header. Block seals are simulated.

[The recorded path](node-path.txt) is the three receipt node lookups
at index 17 in order. Each row contains the requested hash and the
serialized value returned from `byDigest.Get`, both in hexadecimal.
The test block uses 17 ordinary transfers at 83,744 gas each before
the decision. The receipt proof is 621 bytes of serialized nodes,
excluding framing, the header and the transaction proof.

[The Rust check](project-cases.rs) recomputes each hash using both
library revisions. [The kernel check](TrieCases.lean) verifies the
links and the complete typed receipt from the original revocation
example, including the accumulated gas. The preceding transfer cannot
use this proof. Omitting the leaf at index 17 gives an incomplete
proof, whereas the first two nodes prove absence at index 19.
[The runner](check-openings.py) also substitutes a release into a
temporary copy. The kernel must reject that altered decision.

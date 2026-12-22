# When can the wallet still show Done?

The first included block counts for display. This is a statement about a
selected branch at a completed check. The block can be replaced. Spending
has its own depth rule.

## Recheck results

[CurrentBlock](CurrentBlock.lean) models one sent or confirmed record
on the public path with bounded coin proofs. A block is identified by
height and hash, on the same network. A previous success stands only
while the checked view holds that block. A shorter branch, a different
block at the same height, lost agreement on the tip or a different
network retires the old success. With no evidence the payment stays
pending. A hint only tells the verifier where to look.

[ConfirmHistory](ConfirmHistory.lean) proves the result for any finite
sequence of these checks. A displayed success has an uninterrupted
suffix of views containing the block, starting at the initial success or
at a fresh confirmation. Even if the earlier branch comes back, a
subsequent check needs new evidence after a disagreement or replacement.

[DisplayPayment](DisplayPayment.lean) gives the ordinary coin reveal
case. Each initial or newly accepted confirmation must identify the
original transaction digest and output leaf and have successful
[paired inclusion](../inclusion.md) at one index. When current execution
agrees with those roots and is recorded as in the [journal](../journal.md),
a retained notice identifies the exact payment. With transaction
binding, checked calls and the marker in view, `paidOnce` proves that
the selected history charged that input exactly once and still records
it as spent. It makes no claim that competing histories have identical
payments.

[HintWindow](HintWindow.lean) proves what the fallback lookup may
inspect. It covers the newest 16 blocks after the checkpoint, or fewer
if needed, in descending order without duplicates. The direct receipt
hint can point farther back. This limit excludes header synchronization,
list sizes and verification time. The 40-node bound for a pair of
inclusion paths in Lean does not describe browser downloads. The
browser can rebuild roots from complete block lists.

[PaymentBatch](PaymentBatch.lean) proves that the count, unique IDs and
range checks give exactly one reply for each request. Restoring request
order preserves the total cost assigned to those IDs. Each successful
read accounts for every decoded transaction byte, including saved bytes.
The next group must continue with the remaining budget. This assumes
well-formed envelopes and the actual transaction widths. It does not
certify a transport or replace the subsequent block root checks.
[BatchCases](BatchCases.lean) compares the model with the browser
[reader](batch.mjs) on reordered, incomplete and duplicate replies,
empty bodies, saved transactions and both sides of a batch boundary.

## Correspondence and limits

The opening check runs [the projection](project.py) against pinned
browser sources. It takes the actual recheck, hint, receipt list,
confirmation and Summon functions into a [local driver](capture.mjs).
Thirty observations include replacements, wrong networks, failed work,
wrong roots, unconfirmed state, missing replies, short windows and height
2^48. The driver checks identity, pin retention on pending outcomes and
the expected errors. [DisplayCases](DisplayCases.lean) computes the
display result and fallback read bound on the regenerated observations.
Eight intentionally false claims must fail. Run the opening check as in
[the guide](../openings.md).

The driver controls the tip, headers, replies, time, proof worker and
witness results. The model assumes a coherent view, accurate block
identity, a fixed payment and a sound confirmation verifier. The local
execution link is an explicit premise. These are proofs about completed
decisions, including the modeled refusals. They do not establish
cryptographic soundness, worker correctness, every asynchronous
interleaving or interruption, independent witnesses, permanent finality
or delivery within a time limit.

## Reusing coin pages

[CheckedPages](CheckedPages.lean) models the exact comparison of the
ordered tree index, position, leaf, note and optional salt with current
receipt records. It proves that any page inside an accepted scan equals
the corresponding slice of the receipt stream, regardless of how the
surrounding pages were obtained. This assumes authenticated receipt
decoding. The theorem does not establish that a header is canonical or
that the browser implements the model.

The browser retains references to existing public receipt logs for up
to 256 pages in the current session. It reuses a page only for the same
endpoint, a checked continuation of the previous tip, the same tree and
page number, and an unchanged page root. The first read and changed
pages still use the ordinary page interface. The browser tests exercise
these conditions and recheck receipts, markers and tree roots before
using a key. No decrypted notes or key-specific query results are stored
in this index.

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
The kernel must reject the false claims in the tests. Run the opening check as in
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

On networks using coin pages, the browser retains references to logs for up
to 256 pages in the current session. It reuses a page only for the same
endpoint, a checked continuation of the previous tip, the same tree and
page number, and an unchanged page root. The first read and changed
pages still use the ordinary page interface. The browser tests exercise
these conditions and recheck receipts, markers and tree roots before
using a key. No decrypted notes or key-specific query results are stored
in this index.

## Recovering earlier coins

On the public network the browser reads receipts instead of downloading
the same notes and salts a second time in tree pages. The wallet can
omit the prefix only at a checked ancestor with all three initial roots.
The boundary block itself is checked. A funded first block still needs
genesis. The batch size limits one request. The total work and memory
can still grow with the history after that boundary.

[CoinHistory](CoinHistory.lean) shows that two successful backwards
walks from the same start to the same height reach the identical header,
even across different batch boundaries. This models the parent and
height checks in `HeaderChain::coin_ancestor`. It allows arbitrary
nonempty batches of up to 256 links. The browser can stop earlier.

For the forward path, `receiptHistory` proves that a successful scan
ending at the selected tip yields its full ordered coin event history,
including the note, salt and optional spend marker. It also checks the
marker root at every retained height. This models the complete chain in
`coin_history::Scan::verify` and `ghost_check_coin_spends`. Receipt authentication and tree comparisons
are separate checks in the worker. The theorem assumes a valid selected
chain, binding header and receipt identifiers, accurate decoding and
append-only history with no prior events at an all-initial boundary.
It gives no extra work or finality to the checkpoint and does not prove
those assumptions or the browser implementation.

[An executable example](CoinSamples.lean) satisfies the chain premises
with an append and a spend. The tests require the kernel to reject
skipped links, a changed ancestor, empty batches, noninitial roots,
missing events, an intermediate marker mismatch and an omitted salt.

[CoinStream](CoinStream.lean) checks the cursor used by the public
worker. Starting from an in-range cursor, a successful scan assigns
consecutive, distinct global positions. Completing a tree advances the
count to 2^32. Quiet blocks leave this value unchanged. A later nonempty
block starts the next tree, and the reserved 40-bit sentinel is never
appended. The regressions check both sides of these boundaries.

Given binding batch identifiers for the frames actually encountered,
`sealedCoinHistory` shows that a completed replay after any pause has
the same batch boundaries, headers and ordered history as the verified
input. The verifier and opener consume the same public data. This assumes
faithful frame encoding and decoding and the premises of `receiptHistory`.
It does not prove collision resistance, storage capacity, note opening,
privacy or the correctness of a compiled program.

For matches in verified append order, `latestCoinPath` proves that one
slot suffices across arbitrary batches. The result is the same as first
selecting the last unspent match from the entire sequence and then
requiring its tree state to be eligible. If the newest match is still
waiting, an older eligible match cannot take its place. The worker
checks the resulting Merkle path separately before proving.

## Continuing from the settled block

[CoinResume](CoinResume.lean) models a previously verified prefix through
the block two heights below the old tip. Both that block and the old tip
must still be on the selected branch. Replay starts with the next block,
so it covers both formerly unsettled blocks even on an unchanged tip.

Given the exact receipt history and position at that boundary,
`checkedCoinResume` proves equality with a full replay, including
refusals. For a successful replay ending at a valid selected tip,
`resumedCoinHistory` applies the earlier history and position results.
It identifies every ordered event, its global position, the final count
and each intermediate spent root. The history list in this model denotes
the events represented by the state. It does not prescribe storing them.

`holderRowsStable` preserves the holder's ordered matches and spent bits
when newly added events neither open for the holder nor spend a previous
match. A new match or spend requires reconsidering those results. Even
with unchanged matches, eligibility and the path at the new settled
root need separate checks. `amountCountOnce` shows how to extend the
public commit count for one amount. Save the count through the settled
block. Of the two rechecked blocks and any new blocks, all but the last
two contribute to the next saved count. Including the last two once
gives the count at the new tip.

The proofs assume the same network, checked header identities, complete
authenticated receipt decoding, correct local note and marker matching,
and exact public commit amounts. The caller must verify the final tip
and tree roots and handle rollover. These results do not verify the
implementation, hash functions, branch selection or the initial cost
of discovering a funded key.

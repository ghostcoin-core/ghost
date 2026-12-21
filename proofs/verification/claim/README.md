# What happens to a claimed coin

The high-level native claim sends no public payout. Its successor belongs
to a different key, at number zero, with the entire input less its fee.
A partial payment leaves positive change under the paying key. A full
payment leaves a zero-valued successor. Neither payment wraps a sequence
number. A claim can still move funds at the last number.

[ClaimPolicy](ClaimPolicy.lean) checks those decisions in both directions,
including the comparison with a parsed full backup. It models the checks
after a settled opening and before proof construction. A later check can
still fail. The lower-level builder permits other combinations.

[ClaimRetained](ClaimRetained.lean) uses the ordinary proof equations to
derive the exact change from the input value, public amount and fee.
Given a retained win, the same funded commitment cannot also pay out in
that history. A later authenticated spend of the successor carries forward
the same balance. This uses proof soundness, the selected marker history,
path and opening binding. Linking bytes to the intended key and sequence
number is explicit in `Linked`. There is no proof here of private key
derivation, safe storage or which of two competing submissions will win.

[ClaimBackup](ClaimBackup.lean) checks what the browser can establish.
For every valid triple there is a copy wrong in at least one unasked
position that passes. A browser claim argument can use the exact fee
where the high-level native API would refuse. The argument check alone
does not imply inclusion.

Run `scripts/check-spend-once.sh --openings` with the project's pinned
tools and Node.js. The check rejects unreviewed changes to the source
mapping. It executes the extracted native decision branch with synthetic
amount and key types, including parse refusal. It runs the actual browser
word comparison for all 2,024 triples and all eight mismatch patterns,
then checks the extracted claim arguments with a local fee quote. The
separate client integration tests exercise real proving and restore.

# Recovery of a data commitment

A saved file and an on-chain decision answer two different questions.
The file can still be readable after a revocation. A receipt says which
action consumed the marker on one selected branch. It cannot delete a
copy that has already been shared.

## What follows from a successful recovery

- `RecoveredFile` checks the content domain, the eight-byte length,
  the payload, network binding in the copy header and the exact
  nonce, ciphertext and tag boundaries. The funding check covers the
  file and optional saved copy. Given successful authentication and
  binding of the two compared fingerprint inputs, the recovered bytes
  equal the funded bytes. Balance checks are outside this file gate.
- `RecoveredNote` follows the decoded note through the data type, zero
  number and value, empty rule, salt and reconstructed commitment checks.
  A repeat with the same leaf and length is skipped. A conflicting
  repeat is an error. Unrelated notes that do not authenticate are skipped.
- `RecoveredStatus` uses the tip identity, including the configuration
  and hash, and accounts for the sentinel before the first marker.
  A spent marker can lack a known purpose. In `RecoveredDecision`,
  `Evidence` requires the mapping from marker to input, the content
  identity, stable storage and an authenticated log for each reported
  purpose. Under those hypotheses a recovered revocation rules out a
  release of that input on the same accepted history.

## How much history is revisited

`RefreshRange`, `RefreshHistory` and `CheckedRange` check consecutive
heights, parent links and the end point. They connect an accepted
extension of a valid saved prefix to the same ordered spend log as
full replay. This uses binding of the decoded block and log entries for
the compared hashes. The model checks rewind after interruption, saving
a prefix without its unsettled suffix and replacing a discarded branch.
The height bound keeps accepted sums within the unsigned 64-bit range.

When the previous saved prefix ends two blocks behind the old tip, that
prefix still applies and the tip has stayed level or advanced,
`refreshWork` gives exactly two blocks plus the advance. This counts
blocks visited by the incremental data refresh. Bytes and time depend
on their contents. A first restore or a lost prefix can require older
history. Coin discovery in the browser is a separate operation.

## How to reproduce the checks

Run the [opening checks](../openings.md) with
`scripts/check-spend-once.sh --openings` and the specified node and
library sources. The runner checks 60 named results, including examples,
and requires Lean to reject 11 false claims.

The 64-bit Rust projection exercises `visit_blocks` in 1,728 cases
across six starting heights, 32 lengths and nine variants. The 192
successful ranges, 256 note decisions from the selected `try_note`
branches, 77 receipt positions, four network encodings and 13 size
cases feed the Lean checks. The projection controls decoded headers,
authentication and reconstructed commitment results. It exercises the
decision logic. Key recovery, actual decryption, proof verification,
allocation, durable storage and trust in the selected tip remain
external requirements. The comparison is finite.

For the native client run the following commands from the repository root.

```sh
cargo test --locked --release --manifest-path client/Cargo.toml --test data_funding
cargo test --locked --release --manifest-path client/Cargo.toml --test keep_up_and_reorg -- data_restore::history:: holding_uses_the_settled
cargo test --locked --release --manifest-path client/Cargo.toml --lib -- data::copy:: insertion_and_rewind_keep_positions_links_paths_and_purposes_together
```

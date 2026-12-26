# Coin payments from raw receipts

This package connects [receipt decoding](../receiptread) to
[coin recovery](../coinrecovery), then to [public coin payments](../coinadmission)
and their [tracked encoding](../revealencoding). The input to each block is
an ordered list of raw consensus receipts. The output is the client's history
or first failure, plus the saved session for a later refresh.
The reader's [deferredFold](../receiptread/ReadBlock.lean) theorem
connects the recovery iterator to the same ordered records as the
public block reader, including when an append fails.

## Results

- [WireLogs](WireLogs.lean) proves `rowOrigin` and `loweredIff`. In a batch
  accepted by the receipt reader, every recovered row comes from a successful
  receipt, a log at the coin account, a recognized tag and its required
  payload width. The converse holds too. [WireOrder](WireOrder.lean) gives
  the exact occurrence for a supplied zero-based receipt and log index,
  including repeated bytes. Log indices count unrelated accounts. Only coin
  appends count towards `wirePosition`, which adds the saved count, all
  preceding blocks, earlier receipts and earlier coin logs in this receipt.
- [WireRecords](WireRecords.lean) and [WireBytes](WireBytes.lean) preserve the
  tree number, position, leaf, note, optional salt and event. `legacyIff`
  requires the current opening to be unrelated and the bytes after the first
  156 to be zero before the older opening can contribute. `commitBytes`
  identifies the value, note and salt at offsets 40, 72 and 452. For all
  three reveal layouts, `markBytes` ties the spend to the second topic and
  the global position of the remainder.
- [WireHistory](WireHistory.lean) proves receipt-root equality and successful
  parsing for every block of a successful scan. `receiptFirst` gives the
  receipt error once earlier header and link checks pass. `noPartial`
  gives rollback even if an earlier failure takes priority. `seenAtTip`
  and `tipStatus` account for the retained log and later spend markers.
  `validSpend` excludes zero markers and the reserved position.
- [WirePayment](WirePayment.lean) traces a represented coin to an earlier
  saved opening or a particular successful log. For a scan from genesis,
  `rawBudget` connects the payout and fee words read back at offsets 127
  and 159 of a tracked packet, plus change, to the opened amount. A commit
  also supplies that exact total and salt in the original receipt. For a
  remainder the public payout is separate from its note's amount.
  `rawToPacket` characterizes simultaneous approval, prover-response checks
  and tracked encoding using the original spend events and payment guards.
- [WireReplay](WireReplay.lean) gives `rawReplay` and `afterReplacement`.
  Two successful scans with a still-consistent saved prefix agree with
  replaying that prefix and the replacement suffix. Approval uses those
  spends, excluding the discarded suffix. A matching spend in the new
  suffix blocks both a fresh request and submission of an earlier prepared
  payment in `blockedAtSubmission`.

## Correspondence and assumptions

[project.py](project.py) stages the same native reader and recovery sections
as their parent checks. It substitutes the real receipt parser for the
recovery driver's synthetic record provider. [extract.rs](extract.rs) checks
the Rust syntax of the record accessors, checked iteration, leaf handoff,
padding test, amount comparison, position arithmetic and marker insertion.
It emits the record conversion and ordered traversal used by the proofs.
Exact source digests cover the remaining syntax. This is a checked projection
with explicit adapters. It relies on the correctness of the projection,
Rust compilation, field representations and the parent correspondences.

[driver.rs](driver.rs) feeds synthetic consensus bytes through
[the receipt reader](../../../client/src/receipts.rs) and
[the real scan and refresh routines](../../../client/src/restore/coins.rs).
The 31 kernel comparisons cover the retained checkpoint, 23 scans and
seven replacements. They include mixed legacy and typed receipts, multiple
logs, all coin layouts, mismatched amounts and salts, discarded notes,
malformed receipts, ordering failures, duplicate spends and root failures.
Refresh checks compare a later retry with a full replay. Eleven changed
Rust rules must each change the compiled result and the expected Lean rule.
The kernel rejects their original examples. Eight more edits check residual
source pins and 20 false claims exercise independent negative cases.

Header results and selected hashes, receipt and tree root computations,
topic labels, note openings, commitment reconstruction, ownership and path
observations, fee quotes, prover replies and transaction digests remain
inputs. `Represents` connects a snapshot to its recovered row and status.
`handoff` relates the public payment fields to the encoder. Theorems use
the stated native height and field bounds. The fixture uses local labels
for root equality and artificial public data. It requires no wallet, network,
proof generation or chain deployment.

## Replay

Use a fresh directory, the repository toolchains, cached dependencies
and a matching local Ghost node checkout at `$NODE`. The Go receipt
fixture runs only in the first parent package. From the Ghost repository root
run the following commands.

```sh
set -e
work=$(mktemp -d)
export GOMAXPROCS=2 GOPROXY=off GOSUMDB=off GOTOOLCHAIN=local
export CARGO_BUILD_JOBS=2 CARGO_NET_OFFLINE=true
cd proofs/verification
python3 -B receiptread/project.py "$NODE" "$work/receiptread"
python3 -B receiptread/check.py "$work/receiptread"
for package in coinrecovery revealencoding coinadmission coinvisitor; do
  python3 -B "$package/project.py" "$work/$package"
  python3 -B "$package/check.py" "$work/$package"
done
```

When the four parents have already run in this fresh workspace, run just
the last package. Its checker verifies the parent sources against the
checkout and uses their checked objects in the sibling directories.

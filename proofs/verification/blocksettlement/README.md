# Public transfers from block import to a reopened head

The verified path starts at the empty test-network genesis. Each block
carries the parent hash label, height and accumulated work of its immediate
predecessor. A block stored as a side block may later contribute to the
winning path. Each reward is posted once, after processing that block's
transactions. A competing suffix does not contribute rewards or fees to
the winning path.

## What follows from the model

- [Admission](SettlementAdmission.lean) charges gas against the remaining
  block pool and checks affordability against the payer's updated balance.
  An unsuccessful value call retains its gas effects. Other retained
  contract effects and private postings are outside this transfer profile.
- [Receipts](SettlementReceipts.lean) binds each receipt to its position
  and cumulative gas. The processor supplies the receipt list to the root
  and bloom checks. A disagreement in gas, receipt commitment, bloom or
  state root prevents the model from reaching the writer.
- [Storage](SettlementStore.lean) follows the acknowledged batch through
  body, receipt, header, number and work reads. It distinguishes the root
  in the header from the receipt bytes in the database. All seven active
  tree and lookup fields must agree.
- [Path](SettlementPath.lean) constructs a monetary execution from those
  stored blocks. [Supply](SettlementSupply.lean) proves the public balance
  sum plus retired base fees equals scheduled issuance. The machine starts
  at zero. All accounts outside the distinct participant list remain at
  zero. Individual balances follow from replaying their debits and credits.
- [Head selection](SettlementHead.lean) uses the work comparison and parent
  walk. A successful switch carries the replacement path's equation to the
  reopened header, assuming preservation of individual account reads at the
  committed root. The equality of the balance sum is a conclusion.
- [Capacity](SettlementCapacity.lean) gives a conditional upper bound of
  358 plain transfers at 30 million gas. The tested scheme, empty calldata,
  empty access list and no code execution cost 83,744 gas each. A larger
  upfront reservation can prevent even the last otherwise affordable
  transfer. This bound says nothing about transaction throughput per second.

## Compiled comparison

Run `scripts/check-protocol.sh --settlement /path/to/ghost-node` from the
repository root. The check uses the pinned node snapshot. The
[fixture](record_test.go) builds two branches with a common first block,
eleven account transfers and two empty blocks in total. It uses the
test-network genesis and 30-second reward schedule. Header verification
is supplied. The production processor, state validation, reward calculation,
chain writer and branch selection run locally with no networking or sealing.

Each of eight insertions is followed by closing the database and opening
it again. Both Pebble and LevelDB must yield the same trace. The test checks
the stored transactions, receipts, bloom, seven fields and every canonical
parent. It compares balances at the inserted block and at the selected
head, including an untouched account. [The generated rows](SettlementEvents.lean)
use equality labels for blocks and preserve the exact quantities.

The kernel checks [both paths](SettlementHistory.lean) and
[the switch](SettlementReopen.lean). The original head remained selected
during three side imports. The final height index, newest first, was
`[8, 7, 6, 5, 1]`. The selected five-block path held
34,617,514,651,886,070,594 wei and retired 262,521,612,216,512 wei.

## Limits

The general theorems assume the stated transaction observations, valid
handler outcomes, the active header profile and consistent inputs to the
writer. Gas usage, call status, signature checks, proof of work, trie
encodings and digest observations are supplied. The storage model uses
acknowledged writes and the readback theorem assumes faithful per-account
reads. The finite tests exercise ordinary closes and reopens. They do not
establish crash atomicity, arbitrary database behavior or equivalence of
the entire node to Lean.

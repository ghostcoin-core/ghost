# A commitment after later appends

A successful deposit records the tree number, the leaf position in the
tree and the commitment. On the same retained branch, later appends
cannot take that position or replace the leaf. A proof path can change
as more leaves arrive. The leaf's position stays fixed.

## What the kernel checks

[The history theorem](FrontHistory.lean) starts at an empty tree or a
frontier consistent with its earlier leaves. The frontier is the small
set of intermediate hashes the node uses to extend the tree. Induction
over the successful appends gives a distinct global position for every
row, preservation of all earlier leaves, and an exact count. Coin and
data trees have distinct domains. The result is per tree kind.

[The boundary theorem](FrontBoundary.lean) selects the last state of
the row's tree within the history. It constructs a path of the correct
length and position whose fold recovers that root. A later tree can
start only after the current one filled and at a different height from
the fill. This uses a chronological history supplied to the model.

[The funding theorem](FrontFunding.lean) combines that path with a
retained deposit report. If a checked spend names this root and
position and the stated binding conditions hold, its fingerprint and
gross amount agree with the deposit terms. The [examples](FrontExamples.lean)
instantiate the append relation at the positions of a signed coin
deposit and two data deposits. These examples check positions and
nonzero words independently of the interpretation of the hash.

## Cost of an append

[The loop proof](FrontMachine.lean) relates the node's shifts to the
recursive calculation. The last carry exits the top exactly when the
tree fills. At release depth an append combines at most 32 pairs. The
two loads for confirming the next position and appending read at most
72 tree storage words together, independently of the number of blocks.
The bound excludes optional indices, journaling, the block-start record,
history queries, proof generation and the rest of block processing.

[The reader](FrontRead.lean) keeps every live word and the destination
of a carry. It preserves validation and root calculation. [The store
proof](FrontStore.lean) compares actual word values before and after
the write. It allows stale words in unused slots and proves the same
persistent state as reading all slots, including a full reset at rollover.

## Reproduction and assumptions

Run `scripts/check-spend-once.sh --openings` as in the [opening
guide](openings.md). The [source checker](project-frontier.go) matches
the selected node's tree functions, extracts the mask operator and
regenerates [the selector](FrontSelect.lean). A negative case must fail
when the model discards a carry destination.

The correspondence uses a source projection and a manual translation
of the loops. Lean does not execute the node binary. The history contains
only appends whose surrounding transaction survived all checks. A
reorganization can remove a row. The proof assumes the selected history,
ordinary storage semantics, correct hash evaluation and the binding
premises stated at the point of use. It neither establishes consensus
finality nor guarantees access to historical paths or headers.

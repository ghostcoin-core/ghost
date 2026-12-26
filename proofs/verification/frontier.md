# A commitment after later appends

A successful deposit records the tree number, the leaf position in the
tree and the commitment. On the same retained branch, later appends
cannot take that position or replace the leaf. A proof path can change
as more leaves arrive. The leaf's position stays fixed.

## Extending a restore snapshot

[The restore proof](FrontRestore.lean) constructs a frontier from the
last leaf and its path. At each set bit of the position, that leaf's left
sibling is precisely the complete subtree the next carry needs.
[The anchor proof](FrontAnchor.lean) shows that reading this frontier
computes the path fold. Given an authentic root, the verified count and
the existing local path-binding premise, a match identifies the last
leaf and all the active siblings. Appending any fitting suffix now
produces the same root as rebuilding all levels from the reference leaves.
An empty tree starts from the blank frontier.

[The work bound](FrontWork.lean) checks that reusing the same verified
prefix gives exactly the same frontier as replaying both parts together.
For a depth-32 tree, seeding and appending *k* new leaves uses at most
*k* + 33 parent hashes inside the carry loops. This follows by charging
one unit per occupied subtree. The [shared root reader](FrontSkip.lean) skips the low zero bits of the
count up to the tree depth. At each skipped level the old step combines
two identical empty subtrees, exactly the next entry of the empty table.
The proof works for any deterministic parent operation and any values in
unused slots. It connects the state reader and restore path to the same
full fold and then to the padded tree.

For the release depth the table is precomputed. An empty or full tree
needs no parent hashes to read its root. A partially filled tree uses 32
minus the number of trailing zero bits in its count. For example, a tree
with 4,096 leaves needs 20 parent hashes and one with 4,097 needs 32.
These bounds exclude table construction, storage and block validation.

The Go projection matches the two loops and the last-leaf checks. The
result covers one coin or data tree at a time. It assumes an ordered
history and a verified common prefix on the chosen branch. Header
selection, storage, page checks, marker lists and reorganization handling
remain separate from these equivalences.

## What the kernel checks

[The tagged input proof](TaggedInput.lean) relates the streaming Go
writer to the previous array of input slices. Under the digest library
contract, writing two adjacent slices equals writing their concatenation
and an empty write leaves the state unchanged. The proof preserves the
one-byte tag length, tag bytes and every input in order. It instantiates
the result at the empty leaf and both parent domains using the projected
node tags. It assumes the library contract and leaves the digest itself
opaque.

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
the selected node's tree functions, checks the empty table and extracts
the mask operator and trailing-zero width to regenerate
[the selector](FrontSelect.lean). The bit scan models the specified result
of the 64-bit count operation, including 64 for zero. Negative cases
reject missing carry destinations, skipped live slots and a read beyond
the reduced-depth table.

The correspondence uses a source projection and a manual translation
of the loops. Lean does not execute the node binary. The history contains
only appends whose surrounding transaction survived all checks. A
reorganization can remove a row. The proof assumes the selected history,
ordinary storage semantics, correct hash evaluation and the binding
premises stated at the point of use. It neither establishes consensus
finality nor guarantees access to historical paths or headers.

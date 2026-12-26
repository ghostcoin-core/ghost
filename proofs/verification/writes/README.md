# Can an unrelated write make a spent marker free?

The marker is a storage word under the coin or data marker account.
The same slot number can be used under a different address. The
[write rules](WriteRules.lean) prove that a write to a separate account
leaves the entire watched word unchanged, even for a zero value written
at the same slot number.

## What the model establishes

- The projected coin and data tree accounts, escrow, totals, key
  registry and policy registry differ from both marker accounts.
- [StorageFrames](StorageFrames.lean) covers an arbitrary depth of
  nested calls. A static frame cannot store. A normal store uses the
  frame's own address. In the projected frozen opcode list, local
  storage is allowed. Calling with another code context, delegation,
  contract creation and destruction are restricted.
- [StorageDomains](StorageDomains.lean) compares the marker prefixes
  in [the opening layout](../OpeningLayout.lean) with the node's
  marker index and block record prefixes. The encoded input strings
  differ for **all** suffixes. The step from different messages to
  different storage keys requires binding for the two specific inputs.
  This matters because the index and markers can share an account.
- [WriteHistory](WriteHistory.lean) joins the other edits with the
  direct marker guard and nested rollback. In every retained history
  meeting these conditions, an earlier occupied word stays exactly
  as it was. The occupancy increase equals the number of successful
  charges. A first charge leaves the word equal to one. No later
  retained edit can clear it. Discarding a whole scope restores the
  state and its list of charges together.

## Reproduce the checks

Run `scripts/check-ledger.sh` in the
[verification environment](../README.md). The [projection](project.py)
pins the selected sources. [Go syntax inspection](project.go) parses
the non-test files directly in core, core/ghosttree, core/ghostpriv,
core/vm, core/types, params/ghost and consensus/randomx. It inventories
direct calls named `SetState` and extracts the addresses, opcode table
and metadata tags. The result must match [WriteLayout](WriteLayout.lean)
byte for byte. The opening job independently checks the direct guard
and the two marker prefixes.

The 17 listed calls include two genesis assignments and an external VM
adapter. Those three are outside the retained, built-in interpreter
model. The other 14 are covered as follows.

| Assignment | Model |
| --- | --- |
| Marker charge | Direct guard and word one |
| Escrow, totals, key and policy registrations, tree storage | Separate fixed accounts |
| Index commit and the two block lookup words | Separate tree account or tagged metadata in a marker account |
| Interpreter store | Current storage address |

[The VM overlay](record_test.go) runs a policy nested inside another
policy and an ordinary caller on in-memory state. It uses the same
numeric key at five addresses, including both actual marker accounts.
It tests seven keys with four values each. It verifies the live words
and rolls back the call. [StorageCases](StorageCases.lean) compares
the observed results with the model using distinct representative
caller and policy addresses. Seven wrong claims about the frame and marker rules must be rejected.

## Paired lookup and marker writes

An insert changes a predecessor and adds a leaf. Updating the two paths
separately first computes a temporary value for every common ancestor.
The paired implementation stores the separate branch of the added leaf
in a local array, writes each common ancestor once, then schedules the
buffered branch. This preserves the first occurrence of each slot.

- [PairedPaths](PairedPaths.lean) proves when the two shifted positions
  coincide and why reading the low sibling is enough at the fork. The
  parent and zero-slot fallback functions are arbitrary deterministic
  functions shared by the two algorithms.
- [PlannedWrites](PlannedWrites.lean) models the first-write list and
  last-write map. Moving the final shared writes ahead of a disjoint
  branch leaves both observations unchanged, including earlier edits.
- [PathOrder](PathOrder.lean) proves equality for every pair of in-range
  positions, all leaf values, and any initial store. At depth 40 the
  branch fits the array. With distinct positions and first common level
  J, the paired computation makes 40 + J − 1 parent calls instead of 80.
  The count excludes leaf hashes, addressing, and trie operations.

[The ledger projection](../project-ledger.go) checks the full bodies
of the Go path loops, read and write helpers, insert guard and commit
loop. The compiled node tests compare all scheduled keys, values and
their order with a sequential reference for the four set layouts,
four position patterns and every possible fork. Three additional
kernel controls cover early merging, stale values and reordered writes.

The proof treats a node slot as a level and an index. It assumes the
storage encoding keeps different slots distinct, the underlying reads
are stable and the implementation runs the projected statements.
It does not prove the Go compiler, the storage trie or crash recovery.

## Fixed slot addresses and insertion buffers

[The slot projector](slots/project.go) reads the table dimensions, key
and field bytes, comparison operators and buffer sizes from the indexed
tree Go syntax. It checks the fill loops, return branches, path guards,
allocation and ordering, child references and final index update. The
ledger projection checks the key derivations, plan and commit loops.

- [SlotTables](SlotTables.lean) compares the projected byte slices with
  the direct five-byte position encoding. For each set, 132 addresses
  cover the count, root reference, two columns over 41 path levels and
  three fields for each of 16 index nodes. Every table hit is in bounds.
  Every miss derives the original address. The tables store no values.
- [SlotBuffers](SlotBuffers.lean) proves that appending to an initially
  empty local slice preserves every step and prefix. The first 16 steps
  fit the initial buffer. Both walks retain the length check at 256.
  For any finite routine that can branch on its reads, lazy allocation
  and fixed addresses preserve the observed reads, planned writes,
  return value and ordered commit or discard.
- [SlotInsert](SlotInsert.lean) combines the new leaf, predecessor,
  optional count, both paths and four ordered index edits. At in-range
  positions there are at most 92 planned operations. A coin marker
  with fork level 40 reaches this bound. Repeated physical keys keep
  their first position and last value. The final list has no duplicate
  keys, every entry has a value and the reserved order capacity suffices.

The compiled tests reconstruct slot bytes for all four sets, observe a
commit and rollback and exercise long lookup paths for coins and data.
The checks reject 16 unsupported Go edits and 12 false Lean claims. For
eight further Go edits the changed projection must invalidate both the
named theorem and a concrete example that passed on the original.

The model takes a successful predecessor search and its chosen reference
as inputs to the full insert. Earlier failures are covered by the general
finite routine comparison when the projected operations run. Words are
labels for the same encoded values on both sides. Address equality uses
only deterministic derivation. The separate comparison of paired and
sequential paths retains the logical slot assumptions above. These results
assume faithful projection, stable state during each plan and ordinary
Go map, slice and integer semantics on the represented inputs. They do
not bound allocator overhead, prove the compiler or establish throughput.

## What remains assumed

The model requires that live storage contexts do not start at either
marker account and that a new storage context does not acquire such an
address. It assumes the projected guards, account routing and journal
restore actually run, and that no whole-account reset, deletion,
external interpreter or unmodeled state change replaces the watched
storage. The inventory is a change detector for selected direct calls,
not a compiler proof of all Go behavior. Genesis, indirect calls,
persistent database recovery and cryptographic binding are outside the
claim.

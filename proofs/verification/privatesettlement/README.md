# Private coin settlement through a fork

This profile checks the public test network from its empty genesis. Each
modeled block contains no transaction, a successful signed coin deposit or
one successful version 2 coin reveal. It permits a producer to be a payer or
recipient. It includes the transaction fee, change append and block reward.

## Results

* [Inventories](NoteStock.lean), [single changes](NoteDelta.lean) and
  [histories](NoteSeries.lean) partition supplied opening labels into live
  and spent entries. Every payout consumes one live entry and creates a
  fresh change entry, including zero-valued change. A spent input and its
  marker remain unavailable under any later successful extension.
* [Opening correspondence](PrivateOpening.lean) relates an existing
  verified coin witness to the selected input, payout and change. Two uses
  of the same verified input have the same slot. The second cannot pass
  even if its output label and pricing reference differ.
* [Admission](PrivateAcceptance.lean) and [widths](PrivateAmounts.lean)
  check the parent base fee, signed fee bid and balance reservation,
  positive deposit below 2^96, current or previous reveal price, coverage,
  burn and tip. A deposit cannot raise the total incoming counter to 2^256.
  At a bounded start, accepted reveals satisfy the node fee predicate and
  their payout, fee and change each fit 96 bits.
* [Block traces](PrivateTrace.lean) refine the retained value program.
  [Supply](PrivateSupply.lean) and [branches](PrivateBranch.lean) show that
  at any accepted prefix, public balances plus live note value plus burned
  fees equal scheduled issuance. The stored counter difference equals live
  value. All accounts outside the duplicate-free support have zero balance.
  Alternative branches start at their shared parent.
* [Positions](PrivateEntries.lean) count every append. A reveal's marker
  points to the position of its own remainder. [Readback](PrivateReadback.lean)
  checks each prefix and [evidence](PrivateEvidence.lean) connects the
  final stored words to the observed balances and spent markers.

## Node comparison

A [test overlay](record_test.go) imports two branches with the existing
header and proof test doubles. It checks both Pebble and LevelDB on disk,
including the root index, tree fields, receipt locations, beneficiaries,
lookup tags and marker positions. It closes and reopens the database after
each import batch. The first four blocks agree. Replacing the two-block
suffix with three blocks of greater total work removes the old spends.
The alternative spends the original deposit again, with a different
recipient and change. This is on a different canonical history.

The [projection](project.py) requires identical observations from both
stores and reproduces [the checked rows](PrivateEvents.lean). Keys are the
synthetic accounts' actual public addresses. The opening labels, assigned
marker numbers and change amounts belong to the fixture. No private note
contents are inferred from public receipts.

| Canonical observation | Incoming | Outgoing, including fees | Live value | Recorded markers |
| --- | ---: | ---: | ---: | --- |
| First branch at height 6 | 1.5 | 1 | 0.5 | 1, 2 |
| Replacement at height 7 | 1.5 | 0 | 1.5 | None |
| Replacement at height 10 | 1.5 | 1.5 | 0 | 1, 3, 4 |

The table uses whole coins. Lean uses integer base units, including the
fractional fees. The final accepted branch has 69,203,325,992,690,280,850
public base units and 32,171,288,108,454,176 burned base units. All three
balances and the two counter words are checked after every block.

## Assumptions and replay

The profile assumes successful message execution, authentic signed bodies,
valid roots, correct opening and marker association, accepted headers,
honest source projection and functioning storage. The fixture supplies the
proof decision. The opening theorem is conditional on the statement
model's verified input. Commit usage is represented by observed net gas
with zero modeled refund. The branch choice is supplied by the node.
Unrelated VM effects, bundles, data and policy operations, crashes and
network finality are outside this profile.

Run the required settlement checks from the repository root with
`scripts/check-protocol.sh --settlement /path/to/ghost-node`. The checker
reuses matching modules just built by [block settlement](../blocksettlement)
in the fresh workspace. It compiles the node comparison and the
[false claims](PrivateControls.lean) in the kernel. No live network or
production keys are required.

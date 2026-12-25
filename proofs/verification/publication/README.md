# Which block gets published?

[Publication](Publication.lean) proves the return status and exact ordered
actions of `BlockChain.writeBlockAndSetHead` and its public wrapper.

- A closed mutex returns the stopped error. Acquiring it brackets the
  internal call with one lock attempt and one deferred unlock.
- The state write precedes fork selection. A selected block with a
  different parent also requires a successful reorganization. Each error
  stops at its own stage and preserves the observed error identity.
- A side block keeps the old head. The node removes the candidate from
  the future queue and sends just a side event.
- A canonical block becomes the head before queue removal. The node sends
  a chain event with the block, hash and log list. A separate logs event
  requires a nonempty list. The caller controls the final head event.

[PublicationEffects](PublicationEffects.lean) separates notifications for
earlier blocks from the final candidate. The reorganization rewrites the
intermediate heads in chain order, announces displaced blocks and removed
logs, then replays logs from the newly canonical prefix. [ReorgEvents](ReorgEvents.lean)
proves the log order and multiplicity for arbitrary input lists. A whole
block is appended before testing whether the batch exceeds 512 entries.

## Reproduce

In this directory with the project's Go and Lean toolchains, set `NODE`
to an archive of the selected ghost-node commit and run

```sh
work=$(mktemp -d)
python3 -B project.py "$NODE" "$work"
python3 -B check.py "$work"
```

[The extractor](project.go) checks the types and gate shapes, extracts the
success branches, payloads, status values and batch threshold, and rejects
two altered comparisons. [The test overlay](record_test.go) runs 21 public
or lock-held calls on empty in-memory chains. Synchronous feed subscriptions
capture the send order. One test reader withholds total difficulty from the
selector. Other cases cover unknown and header-only parents, all combinations
of head notices and log presence, and chain switches on both sides of the
batching threshold. No block is mined or executed. [The kernel checks](PublicationCases.lean)
compare status, error, head, queue removal and messages. Eight deliberately
false claims must fail.

## Boundaries

The model assumes normally returning helpers and faithful translation of
the selected Go statements. It takes state-write results, fork choice,
ancestry segments, collected logs and reorganization errors as observations.
Head writes and feed sends denote calls. Durability, subscriber processing,
mutex scheduling and crash recovery are outside the model. In particular,
a failed selection can leave the block stored. A return without publication
does not imply a storage rollback.

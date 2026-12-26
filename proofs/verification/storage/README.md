# What survives a block write?

[Storage](BlockStorage.lean) proves the order of `BlockChain.writeBlockWithState`
and the conditions for each returned result. Successful calls acknowledge
an ordered prefix of the batch, state commit and archive flush. An error
can occur after earlier work was acknowledged.

| Path | Acknowledged work |
| --- | --- |
| Missing parent difficulty | None, and no batch submitted |
| Critical batch error | None, process exit with persistence unspecified |
| State commit error | Block batch |
| Archive trie error | Block batch and state commit |
| Path or cached success | Block batch and state commit |
| Archive success | Block batch, state commit and archive flush |

[Batch](Batch.lean) checks the raw write order, distinct key shapes,
preimage enumeration and addition of parent and block difficulty.
[Readback](Readback.lean) proves each written key's value if the backend
makes the acknowledged puts visible in order and no later change
overwrites those values. The state trie has a separate lifecycle.
The writer does not publish the head.

[Retention](Retention.lean) proves the cached writer's 128-block boundary,
strict pressure and elapsed-time comparisons, and release of exactly the
expired prefix in priority-queue pop order. It verifies recovery of the
height from the signed priority for all 64-bit heights. The oldest-first
corollary uses heights below 2^63 and the queue's greatest-priority rule.
It assumes integral byte counts and configured sizes represented exactly
by Go's floating-point storage-size type. The cached writer continues
after the cap and mature flush calls regardless of their returned errors.
A reset of the counters alone does not establish a durable flush.

## Compiled checks

[The Go overlay](record_test.go) uses synthetic post-states, receipts and
blocks on empty local chains. No funds, execution or mining are involved.
It verifies the actual batch keys and values, then closes and reopens
temporary LevelDB and Pebble databases. All 12 cases retained the raw
block, body, number mapping, total difficulty, receipts and preimage.
The [recorded observations](StorageCases.lean) show which state roots
could be reopened after a clean stop on both backends.

| State mode | Without head publication | With head publication |
| --- | --- | --- |
| Hash archive | Available | Available |
| Hash cached | Unavailable | Available |
| Path | Unavailable | Available |

Three returned-error cases cover missing parent difficulty and ordinary
read-only state and archive trie configurations with a separate writable
block store. Five 129-block runs exercise the exact time threshold,
missing and present canonical headers and a storage update exceeding
the 2 MiB dirty cache. The pressure fixture verifies that the oldest
node is written and the cache shrinks below the cap at block 129.

## Reproduce

Use the project's Go and Lean toolchains. In this directory, set `NODE`
to an archive of the selected ghost-node commit and run

```sh
work=$(mktemp -d)
python3 -B project.py "$NODE" "$work"
python3 -B check.py "$work"
```

[The recognizer](project.go) checks the typed writer, nested raw write
functions, key constructors and critical exit. It extracts the batch
order, key shapes and thresholds. Two modified Go guards must be rejected
and ten false Lean claims must fail. The proofs assume faithful translation,
successful serialization and staging, valid call inputs and the observed
helper results. The clean-stop tests do not simulate a crash. No critical
exit is invoked. The model leaves backend atomicity, synchronization,
recovery from interrupted writes and the correctness of trie computation
outside the proof.

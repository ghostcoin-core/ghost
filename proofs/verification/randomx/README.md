# RandomX epoch schedule, cache lifecycle, and header validation

This package verifies the consensus control logic around Ghost's RandomX
proof-of-work engine in `ghost-node` (pinned at commit `68ae1d33`). It links
extracted Go AST constants and live `go test` observations directly to Lean 4
theorems covering the key-block schedule, bounded cache residency, and header
seal validation.

## Pinned parameters

| Parameter | Value | Source |
| --- | ---: | --- |
| Default epoch length (`DefaultEpochLength`) | 8,192 blocks (`2^13`) | `consensus/randomx/randomx.go` |
| Default key lag (`DefaultKeyLag`) | 256 blocks (`2^8`) | `consensus/randomx/randomx.go` |
| Initial genesis-keyed window (`E + L`) | heights `0 .. 8448` | `consensus/randomx/key.go` |
| Resident cache limit (`maxCaches`) | 3 caches | `consensus/randomx/randomx.go` |
| Protected recent epoch keys (`recentKeys`) | at most 2 keys | `consensus/randomx/cache.go` |
| Consensus gas limit range | `28,000,000 .. 30,000,000` | `params/ghost/gaslimit.go` |
| Gas limit step divisor (`GasLimitBoundDivisor`) | 1,024 | `params/vars/protocol_params.go` |
| Future timestamp drift (`FutureDrift`) | 30 seconds | `consensus/ghostrules/params.go` |
| Maximum timestamp (`maxTimestamp`) | `2^63` (exclusive) | `consensus/ghostrules/timestamp.go` |
| Ghost header RLP items (`ghostHeaderItems`) | 23 items (7 Ghost fields) | `core/types/header_ghost.go` |

## What Lean proves

- **Epoch and key-block schedule ([KeySchedule.lean](KeySchedule.lean)):**
  Proves universally over all block heights `h : Nat` and positive epoch
  lengths `e` that `seedHeight e l h` is deterministic, always a multiple of
  `e`, monotone in `h`, equals `0` throughout the initial window `h ≤ e + l`,
  remains constant across every `e`-block epoch plateau
  `q * e + l + 1 ≤ h ≤ (q + 1) * e + l`, and transitions exclusively at
  `h = q * e + l + 1` (`q ≥ 1`) in single steps of `+e`. Proves
  `seedHeight e l h ≤ h`, strict ancestry `seedHeight e l h < h` for all
  `h > 0` (only genesis keys itself), and for all `h > e + l` both the
  anti-grinding lower lag bound `h - seedHeight e l h ≥ l + 1` (preventing
  same-epoch key grinding) and the freshness upper bound
  `h - seedHeight e l h ≤ e + l`. Proves exact equivalence between the
  mathematical schedule and Go's 64-bit bitwise expression
  `(h - l - 1) &^ (e - 1)` for all power-of-two `e = 2^k` (`k < 64`) and all
  `h : UInt64`, and proves that `protectRecent` always covers both the tip's
  key height and the next block's key height.

- **Cache residency and bounded memory ([CacheLifecycle.lean](CacheLifecycle.lean)):**
  Models `cacheSet` (`canGrow`, `oldestFree`, reference counts, long-lived
  sealer leases, and protected `recentKeys`) as a deterministic state machine
  and proves across arbitrary operation sequences that resident entry count
  never exceeds `limit` (`maxCaches = 3`), keys remain unique, `leases ≤ refs`,
  built caches equal freed plus resident caches (no unfreed cache leaks),
  hits are deterministic without eviction or rebuild, held entries
  (`refs > 0`) are never evicted, unprotected free entries are evicted in
  least-recently-used order, and protecting the current plus previous epoch
  keys (`recentHeights`) prevents thrashing across epoch boundaries under
  arbitrary historical verification traffic while reserving immediate admission
  capacity for both active epoch keys.

- **Header seal and consensus validation ([HeaderVerify.lean](HeaderVerify.lean)):**
  Proves that `sealValid h d = true` is equivalent to `0 < d ∧ h ≤ (2^256 - 1) / d`
  and equivalently `h * d < 2^256` for all `h : Nat` and `d > 0`, that zero
  difficulty and seals above target are unconditionally rejected, that seal
  validity is monotone in difficulty, that 40-byte `sealHash || nonce` inputs
  are injective, and that `sealer.go`'s `sealDelay` matches `CheckTimestamp`'s
  future-drift rule. Proves a full biconditional characterization
  (`verifyHeader_iff`) connecting `verifyHeader` to all structural, timestamp,
  difficulty, gas-limit range and step, EIP-1559 base-fee, disabled-field,
  23-item Ghost layout (`core/types/header_ghost.go`), empty uncle-hash, zero
  mix-digest, zero-uncle (`VerifyUncles`), and PoW seal invariants simultaneously,
  along with unconditional rejection theorems for every violated check.

- **Height and lookup records ([HeightRecord.lean](HeightRecord.lean))**
  A branch starting at height zero with each child accepted by the
  checked header rules has height no greater than its timestamp, and
  height strictly below `2^63`. Storing height plus one in a 64-bit word
  always leaves zero available for absence. A direct helper call at
  `2^64 - 1` is outside this range. The guard rejects it before mutation.
  For decoded list records, the first change in a later block sets the
  position, subsequent changes preserve it, and a read in a different
  block omits the list. The [journal](../project-journal.go) and
  [marker](../project-spend.go) projections check the guards and record
  operations with the openings suite. This argument assumes successful
  storage reads and distinct record slots.

- **Live Go tie-in ([RandomXCases.lean](RandomXCases.lean)):**
  Verifies all 28 `SeedHeight` observations (including `2^64 - 1`), the
  protected-recent and plain-LRU `cacheSet` traces, 24 `SealValid` boundary
  cases, 3 `VerifyUncles` cases, 7 `sealDelay` boundary cases, and 20 live
  `verifyHeader` runs recorded directly from `ghost-node` against the Lean
  models.

## Reproduction

With Lean 4.24.0, Go, Python 3, and a read-only checkout of `ghost-node` at
commit `68ae1d330882c3d9deb72bb85d3657c4da9d6143`:

```sh
work=$(mktemp -d)
python3 -B proofs/verification/randomx/project.py <ghost-node-dir> "$work"
python3 -B proofs/verification/randomx/check.py "$work"
rm -rf "$work"
```

`project.py` verifies exact SHA-256 digests of all 16 pinned Go source files,
parses their AST with `project.go` to regenerate and compare
[RandomXLayout.lean](RandomXLayout.lean) byte-for-byte, runs `go test` with the
[record_test.go](record_test.go) overlay plus 10 existing `consensus/randomx`
unit tests and two lookup height tests, and compares [RandomXRows.lean](RandomXRows.lean) byte-for-byte.
`check.py` compiles all modules with `-DwarningAsError=true`, verifies that
every theorem uses only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), and confirms the kernel rejects all 13 negative controls.

## Scope and assumptions

- **RandomX cryptography and VM execution are assumed, not proved.** The
  Argon2d cache initialization, Blake2b hashing, AES/SuperscalarHash/VM
  bytecode execution, JIT/interpreter backends, and C/C++ implementation in
  `consensus/randomx/librandomx/` are outside the Lean model. The proof treats
  the 32-byte RandomX output as an abstract value checked against the
  consensus target.
- **Cryptographic hash functions and RLP byte encoding are assumed.** Collision
  resistance of Keccak-256 (`SealHash`, header hashing) and low-level RLP byte
  encoding outside the Ghost header field-presence layout rules are not modeled.
- **Sequential cache model and Go runtime.** `CacheLifecycle.lean` models the
  atomic critical sections of `cacheSet` sequentially; Go's compiler,
  `sync.Mutex`/`sync.Cond` scheduling fairness, and CGO memory deallocation are
  assumed faithful to the pinned Go source.
- **ASERT curve arithmetic is checked separately.** `HeaderVerify.lean` checks
  exact equality against `requiredDifficulty` and positivity; the fixed-point
  ASERT difficulty curve itself is verified in [../clock/](../clock/README.md).

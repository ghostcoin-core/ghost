# Miner Candidate Parity, Snap-Sync Pivot Boundary and Checkpoints

This package checks the local decision to offer mining work, parity
between candidate assembly and block import, the transition from snap
sync into full block validation, and checkpoint enforcement in release
and development builds.

## What the Lean 4 proofs establish

- [CandidateParity](CandidateParity.lean) models the candidate transaction
  loop (`miner/worker.go` `commitTransaction`, `applyTransaction`,
  `applyPolicyAction`, `applyBundle`, `applyReveal`) together with
  `core/state_processor.go` (`Process`, `ApplyGhostBundleForPacking`) and
  `core/block_validator.go` (`ValidateState`):
  - Any failing candidate transaction restores both state and gas pool
    identically to before the attempt (`failedCandidateRestoresAll`,
    `gasOverflowRestoresAll`), leaving zero state leak, zero gas-pool
    drift and zero phantom receipts.
  - Gas conservation (`gasPool + usedGas = gasLimit`), transaction/receipt
    count equality, sequential receipt indexing and cumulative gas
    consistency hold across arbitrary candidate lists.
  - For any sequence of candidate transactions whose miner execution
    refines consensus import execution (including stricter packing checks
    such as `ApplyGhostBundleForPacking`), importing the accepted subset
    produces the exact same post-state, remaining gas pool, cumulative gas
    used and receipt list (`minerImportParity`), and passes full
    `ValidateState` when the finalized coinbase is not a frozen policy
    (`sealedBlockPassesValidateState`).
  - Beneficiary frozen-policy exclusion holds for both pre-existing
    policies (`rejectPreExistingPolicyCoinbase`) and policies freshly
    registered inside the same block
    (`rejectFreshlyRegisteredPolicyCoinbase`), unconditionally returning
    `ErrPolicyCoinbase` even when gas, bloom, receipt, tree and state
    roots match.
- [PivotBoundary](PivotBoundary.lean) models `eth/downloader/downloader.go`
  (`splitAroundPivot`, `processSnapSyncContent`, `commitPivotBlock`,
  `importBlockResults`), `core/blockchain.go` (`insertChain`,
  `insertSideChain`, `reorg`) and `eth/sync.go` (`modeAndLocalHead`):
  - In any height-sorted batch, `splitAroundPivot` routes every block at
    `height < pivot` to `before`, exact `height = pivot` to `pivot`, and
    every block at `height > pivot` exclusively to `after`
    (`splitBeforeBound`, `splitPivotExact`, `splitAfterBound`,
    `noPostPivotInBefore`).
  - Stale pivot advancement strictly increases the pivot height by at
    least `fsMinFullBlocks` (64) while preserving a 62-block post-pivot
    full-validation window (`stalePivotStrictlyAdvances`,
    `stalePivotLeavesFullWindow`), and `fsHeaderCheckFrequency = 1` checks
    every seal during snap sync (`everySealChecked`).
  - Across arbitrary traces of snap-receipt prefixes, stale pivot moves,
    pivot commits, full block imports and reorganizations (above, across
    via full re-execution, or below via rewind and re-snap), every
    canonical block at height `h > pivotHeight` has passed full execution
    and `ValidateState` (`postPivotMustValidate`, `noPostPivotSkip`,
    `reorgAcrossValidatesOldSuffix`).
- [Checkpoints](Checkpoints.lean) models `eth/ethconfig/checkpoint.go`,
  `eth/ethconfig/checkpoint_release.go`, `eth/handler.go`,
  `eth/downloader/downloader.go` and `params/vars/network_params.go`:
  - In `ghostrelease` builds (`CheckpointsAllowed = false`, zero
    `checkpointConfig` fields), any node config or chain config setting a
    checkpoint or checkpoint oracle is refused, so every accepted release
    configuration resolves to no checkpoint and verifies from genesis
    (`releaseForbidsConfigCheckpoint`, `releaseForbidsChainCheckpoint`,
    `releaseForcesGenesisOnly`).
  - On non-release networks with a configured checkpoint, `SyncCheckpoint`
    never silently drops it, pins height
    `(sectionIndex + 1) * CHTFrequency - 1` (always strictly above
    genesis, injective in section index) and exact `SectionHead`,
    unconditionally refuses conflicting or multi-header responses at the
    checkpoint height, refuses unsynced or below-checkpoint peers during
    snap sync, and holds propagated blocks below the checkpoint height
    (`configuredCheckpointEnforcedEndToEnd`,
    `snapCheckpointAcceptsIffExact`, `requiredBlockConflictRefused`).
- [MiningHolds](MiningHolds.lean) checks the local worker's decision.
  For any reported peer count, the mainnet model allows new work only
  when the count is positive and the sync check reports no pending hold.
  Missing status keeps the worker waiting. The public networks agree when
  both callbacks are installed. Internal and developer mining stay available.
  The kernel checks 48 rows from the compiled worker, including missing
  callbacks, no peers, one peer and three peers.
- [MinerCases](MinerCases.lean) checks the rollback, import and coinbase
  rows from [MinerRows](MinerRows.lean) against the model.

## Connection to the node implementation

[The projection script](project.py) verifies SHA-256 digests for all 21
inspected Go source and test files at the pinned node commit, runs
[the AST extractor](project.go) to regenerate
[MinerLayout](MinerLayout.lean) and compare it byte-for-byte, and runs a
read-only `go test` overlay ([record_test.go](record_test.go)) across
`./miner`, `./core`, `./eth/ethconfig` and `./eth/downloader` to
regenerate and compare [MinerRows](MinerRows.lean).

The live overlay exercises real `miner.worker.commitTransaction` rollback
(failing nonce-high, nonce-low, insufficient-funds, bad-proof reveal after
`SubGas`, unsupported legacy transaction, reveal and account gas-pool
overflow, and bad-proof bundle after `SubGas`), real miner-versus-import
parity across seven candidate scenarios (including valid ML-DSA-44
transfers, valid reveals and valid bundles), and real `ValidateState`
frozen-policy coinbase rejection for both pre-existing and same-block
policies. The overlay also reads the separate peer and sync decisions and
the combined hold from the worker. The same run executes
`TestMainNetMiningStatus`,
`TestFrozenPolicyCoinbaseInvalid`, `TestCheckpointSettingsOutsideRelease`
and `TestSnapSyncChecksEverySeal`.

[The kernel checker](check.py) compiles every Lean module with
`-DwarningAsError=true`, checks that every declared theorem is present and
depends only on Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), and verifies that the kernel rejects 17 deliberately false
negative controls.

## Reproduce the checks

From the repository root with Lean 4.24.0 and Go installed, given a
checkout of the pinned `ghost-node` commit in `$NODE`:

```sh
work=$(mktemp -d)
python3 -B proofs/verification/miner/project.py "$NODE" "$work/miner"
python3 -B proofs/verification/miner/check.py "$work/miner"
rm -rf "$work"
```

## Scope and assumptions

- The mining decision concerns new work at the sampled worker checks. The
  peer count and sync status can change between reads. The model assumes
  accurate callbacks. It cannot establish connectivity, independent control
  of peers, eventual progress, or withdrawal of previously issued jobs.
  The choice of when to offer work has no effect on block validity.
- The Lean theorems reason over mathematical models of the Go execution,
  downloader and checkpoint logic rather than a verified Go compiler.
- [project.go](project.go) acts as a structural AST change detector for
  the rollback call patterns, `ValidateState` checks, pivot constants and
  routing, and checkpoint build flags; SHA-256 digests pin the full
  inspected Go files against drift.
- Running the `ghostrelease` build-tag Go tests requires the native proof
  verifier library; in this standalone check, `checkpoint_release.go` and
  `checkpoint_release_test.go` are covered by SHA-256 pinning, AST
  extraction and the Lean release-mode proofs, while the non-release
  checkpoint tests, miner rollback/parity overlay, frozen-policy coinbase
  tests and snap-sync every-seal tests execute live via `go test`.
- Cryptographic binding of trie roots, receipts, headers, PoW seals and
  persistent disk crash recovery are outside the scope of these proofs.

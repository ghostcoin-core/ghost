"""Kernel checks for miner candidate parity, snap-sync pivot boundary and checkpoints."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
run = bridge["run"]
MODULES = (
    "MinerLayout MinerRows MiningHolds CandidateParity PivotBoundary Checkpoints MinerCases "
).split()
REQUIRED = {"Ghost.Miner." + name for name in (
    "mainnetOfferIff mainnetNoPeer mainnetInitialSync mainnetMissingStatus "
    "mainnetReady publicMiningAgreement isolatedMiningUnaffected observedMiningAgreement "
    "refinesSelf layoutCandidateGuards failedCandidateRestoresAll gasOverflowRestoresAll "
    "gasConservationStep gasConservationMiner minerCountStep minerCountInvariants "
    "indicesSequentialStep indicesSequentialMiner cumulativeGasStep cumulativeGasMiner "
    "importFoldAppend minerImportParity sealedBlockPassesValidateState "
    "policyPersistsAcrossImport policyCoinbaseRejectsEvenWithMatchingRoots "
    "rejectPreExistingPolicyCoinbase rejectFreshlyRegisteredPolicyCoinbase "
    "layoutPivotRules splitBeforeBound splitPivotExact splitAfterBound noPostPivotInBefore "
    "stalePivotStrictlyAdvances stalePivotLeavesFullWindow everySealChecked "
    "genesisFullSyncValid genesisSnapSyncValid stepPreservesSuffixValidated "
    "tracePreservesSuffixValidated postPivotMustValidate noPostPivotSkip "
    "reorgAcrossValidatesOldSuffix suffixValidatedBoolIff "
    "layoutCheckpointRules releaseForbidsConfigCheckpoint releaseForbidsChainCheckpoint "
    "releaseForcesGenesisOnly nonReleaseNeverDropsConfigured checkpointHeightAboveGenesis "
    "checkpointHeightStrictMono checkpointHeightInjective conflictingCheckpointHeaderRefused "
    "multiHeaderCheckpointRefused unsyncedPeerRefusedInSnapSync snapCheckpointAcceptsIffExact "
    "remoteHeadBelowCheckpointRefused propagatedBlockHeldBeforeCheckpoint "
    "configuredCheckpointEnforcedEndToEnd requiredBlockConflictRefused "
    "observedRollbacksClean observedParityClean observedPolicyCoinbaseClean "
    "sampleParityAndValidation samplePreExistingPolicyRejected sampleFreshPolicyRejected "
    "samplePivotSplitExact sampleCheckpointCases "
).split()}


def main(work):
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        source = HERE / path.name
        if not path.exists():
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), f"{name} differs from the node")
        output = run([*bridge["LEAN"], "-o", f"{name}.olean", path.name], work,
                     LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, name))
    require(REQUIRED == seen, f"Changed kernel results {sorted(REQUIRED ^ seen)}")
    bad = work / "negative"
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)

    preamble = "import MinerCases\nimport MiningHolds\nopen Ghost.Miner\n"
    negatives = [
        (
            "NoLaunchPeer.lean",
            "example : mayOffer 6777973 (some 0) (some false) = true := by decide\n",
            "handing out new work without a compatible mainnet peer",
        ),
        (
            "LostSyncStatus.lean",
            "example : mayOffer 6777973 (some 3) none = true := by decide\n",
            "handing out new mainnet work with no sync status",
        ),
        (
            "SyncStillPending.lean",
            "example : mayOffer 6777973 (some 1) (some true) = true := by decide\n",
            "handing out new mainnet work while a peer is ahead during snap sync",
        ),
        (
            "GasLeak.lean",
            "example : (minerStep sampleExec (initEnv sampleInitState 30000000) (.failDirty 999 123)).gasPool = 123 := by decide\n",
            "a failing candidate leaking gas from the block gas pool",
        ),
        (
            "PhantomReceipt.lean",
            "example : (minerStep sampleExec (initEnv sampleInitState 30000000) (.failDirty 999 123)).receipts.length = 1 := by decide\n",
            "a failing candidate keeping a phantom receipt",
        ),
        (
            "StateLeak.lean",
            "example : (minerStep sampleExec (initEnv sampleInitState 30000000) (.failDirty 999 123)).state.counter = 999 := by decide\n",
            "a failing candidate leaking mutated state",
        ),
        (
            "PostStateMismatch.lean",
            "example : (importRun sampleExec sampleInitState 30000000 sampleFinalEnv.txs).map (·.state.counter) = some (sampleFinalEnv.state.counter + 1) := by decide\n",
            "a miner/import post-state mismatch",
        ),
        (
            "ReceiptCountMismatch.lean",
            "example : (importRun sampleExec sampleInitState 30000000 sampleFinalEnv.txs).map (·.receipts.length) = some (sampleFinalEnv.receipts.length + 1) := by decide\n",
            "a miner/import receipt count mismatch",
        ),
        (
            "PreExistingPolicyCoinbase.lean",
            "example : processAndValidate sampleExec sampleOps sampleInitState samplePrePolicyHeader sampleFinalEnv.txs = .ok (sampleOps.finalize sampleFinalEnv.state 42) := by decide\n",
            "accepting a pre-existing frozen policy as block coinbase",
        ),
        (
            "FreshPolicyCoinbase.lean",
            "example : processAndValidate sampleExec sampleOps sampleInitState sampleFreshPolicyHeader sampleFreshEnv.txs = .ok (sampleOps.finalize sampleFreshEnv.state 99) := by decide\n",
            "accepting a freshly registered same-block frozen policy as coinbase",
        ),
        (
            "PostPivotSplitLeak.lean",
            "example : (⟨65, 1065⟩ : FetchItem Nat) ∈ (splitAroundPivot 64 samplePivotBatch).before := by decide\n",
            "routing a block above the snap-sync pivot to receipt-only import",
        ),
        (
            "PostPivotSkip.lean",
            "example : suffixValidatedBool ⟨64, true, 65, [⟨0, 1, 0, .genesis, true⟩, ⟨64, 64, 63, .snapPivot, false⟩, ⟨65, 65, 64, .snapReceipt, false⟩]⟩ = true := by decide\n",
            "a block above the pivot skipping ValidateState",
        ),
        (
            "UncommittedPostPivot.lean",
            "example : suffixValidatedBool ⟨64, false, 65, [⟨0, 1, 0, .genesis, true⟩, ⟨65, 65, 64, .fullValidated, true⟩]⟩ = true := by decide\n",
            "admitting a post-pivot block before pivot commit",
        ),
        (
            "ConflictingCheckpoint.lean",
            "example : checkCheckpointChallenge sampleCheckpoint.sectionHead false [⟨360447, 0xdead⟩] = .accept := by decide\n",
            "accepting a conflicting header at a pinned checkpoint height",
        ),
        (
            "ReleaseCheckpointBypass.lean",
            "example : syncCheckpoint .release ⟨none, some sampleCheckpoint, none⟩ ⟨none, none⟩ = .ok (some sampleCheckpoint) := by decide\n",
            "allowing a configured checkpoint in a release build",
        ),
        (
            "BelowCheckpointHead.lean",
            "example : checkRemoteHead .snap (checkpointHeight sampleCheckpoint) (checkpointHeight sampleCheckpoint - 1) = true := by decide\n",
            "accepting a snap-sync remote head below the checkpoint height",
        ),
        (
            "UnsyncedSnapPeer.lean",
            "example : checkCheckpointChallenge sampleCheckpoint.sectionHead true [] = .accept := by decide\n",
            "accepting an unsynced peer during checkpointed snap sync",
        ),
    ]
    for filename, content, reason in negatives:
        (bad / filename).write_text(preamble + content)
        bridge["must_reject"](bad, filename, reason)

    print(f"Checked {len(seen)} miner, pivot and checkpoint results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())

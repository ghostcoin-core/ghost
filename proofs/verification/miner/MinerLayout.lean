-- Extracted candidate rollback guards, ValidateState checks, pivot constants and checkpoint rules.
-- core/state_processor.go ApplyGhostBundleForPacking [Snapshot=true Gas=true RevertToSnapshot=true SetGas=true]
-- miner/worker.go (*worker).applyPolicyAction [Snapshot=true Gas=true RevertToSnapshot=true SetGas=true]
-- miner/worker.go (*worker).applyReveal [Snapshot=true Gas=true RevertToSnapshot=true SetGas=true]
-- miner/worker.go (*worker).applyTransaction [Snapshot=true Gas=true RevertToSnapshot=true SetGas=true]
-- miner/worker.go (*worker).applyBundle delegatesToApplyGhostBundleForPacking=true

namespace Ghost.Miner

def rollbackGuardedPaths : Nat := 4
def allPathsSaveAndRestoreStateAndGas : Bool := true
def commitDispatchesAllPaths : Bool := true
def validateStateChecksPolicyCoinbase : Bool := true
def validateStateCheckCount : Nat := 6
def insertChainValidatesState : Bool := true
def nodeFsMinFullBlocks : Nat := 64
def nodeFsHeaderForceVerify : Nat := 24
def nodeFsHeaderCheckFrequency : Nat := 1
def nodeReorgProtHeaderDelay : Nat := 2
def nodeFsHeaderSafetyNet : Nat := 2048
def splitRoutesPostPivotToFullImport : Bool := true
def nodeDevCheckpointsAllowed : Bool := true
def nodeReleaseCheckpointsAllowed : Bool := false
def nodeDevCheckpointFieldCount : Nat := 3
def nodeReleaseCheckpointFieldCount : Nat := 0
def nodeReleaseRefusesAllCheckpoints : Bool := true
def nodeCHTFrequency : Nat := 32768
def handlerEnforcesCheckpointHash : Bool := true

end Ghost.Miner

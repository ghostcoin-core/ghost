import CandidateParity
import PivotBoundary
import Checkpoints
import MinerRows

namespace Ghost.Miner

instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .error e1, .error e2 =>
    if h : e1 = e2 then isTrue (by subst h; rfl) else isFalse (by intro h'; cases h'; exact h rfl)
  | .ok a1, .ok a2 =>
    if h : a1 = a2 then isTrue (by subst h; rfl) else isFalse (by intro h'; cases h'; exact h rfl)
  | .error _, .ok _ => isFalse (by intro h; cases h)
  | .ok _, .error _ => isFalse (by intro h; cases h)

/-! ## Verification of Live Go Observations from `MinerRows.lean` -/

def rollbackRowClean (r : RollbackRow) : Bool :=
  r.preGasPool == r.postGasPool &&
  r.preGasUsed == r.postGasUsed &&
  r.rootPreserved &&
  r.txsPreserved &&
  r.receiptsPreserved

def parityRowClean (p : ParityRow) : Bool :=
  p.accepted + p.failed == p.candidates &&
  p.minerGasUsed == p.importGasUsed &&
  p.minerGasPool == p.importGasPool &&
  p.minerGasPool + p.minerGasUsed == p.gasLimit &&
  p.minerReceipts == p.importReceipts &&
  p.minerReceipts == p.accepted &&
  p.stateRootMatch &&
  p.receiptRootMatch &&
  p.validatePassed

def policyCoinbaseRowClean (c : PolicyCoinbaseRow) : Bool :=
  let forbidden := c.preExistingPolicy || c.createdInBlock
  c.blockAccepted == !forbidden &&
  c.errPolicyCoinbase == forbidden

theorem observedRollbacksClean :
    observedRollbacks.length = 8 ∧
    observedRollbacks.all rollbackRowClean = true := by
  decide

theorem observedParityClean :
    observedParity.length = 7 ∧
    observedParity.all parityRowClean = true := by
  decide

theorem observedPolicyCoinbaseClean :
    observedPolicyCoinbase.length = 3 ∧
    observedPolicyCoinbase.all policyCoinbaseRowClean = true := by
  decide

/-! ## Concrete Decidable Instantiations Linked to the Universal Theorems -/

structure SampleState where
  counter : Nat
  policies : List Nat
  deriving DecidableEq, Repr

inductive SampleTx where
  | okTransfer (gas : Nat) (delta : Nat)
  | failDirty (dirtyCounter : Nat) (dirtyGas : Nat)
  | registerPolicy (addr : Nat) (gas : Nat)
  deriving DecidableEq, Repr

def sampleExec (s : SampleState) (gp : Nat) : SampleTx → StepOutcome SampleState Nat
  | .okTransfer gas delta =>
    if gas ≤ gp then .ok ⟨s.counter + delta, s.policies⟩ gas delta
    else .fail ⟨s.counter + 99, s.policies⟩ 0
  | .failDirty dirtyCounter dirtyGas =>
    .fail ⟨dirtyCounter, s.policies⟩ dirtyGas
  | .registerPolicy addr gas =>
    if gas ≤ gp then .ok ⟨s.counter, addr :: s.policies⟩ gas addr
    else .fail ⟨s.counter + 99, s.policies⟩ 0

def sampleOps : ValidationOps SampleState Nat Nat Nat :=
  { finalize := fun s coinbase => ⟨s.counter + coinbase, s.policies⟩
    deriveBloom := fun rs => rs.foldl (fun acc r => acc + r.payload + 1) 0
    deriveReceiptHash := fun rs => rs.foldl (fun acc r => acc * 31 + r.cumulativeGas + r.txIndex) 7
    isRegisteredPolicy := fun s addr => s.policies.contains addr
    readTreeRoots := fun s => s.counter * 17 + s.policies.length
    stateRoot := fun s => s.counter * 257 + s.policies.length * 13 }

def sampleInitState : SampleState := ⟨10, [42]⟩

def sampleCandidates : List SampleTx :=
  [ .failDirty 999 123,
    .okTransfer 83744 5,
    .failDirty 777 0,
    .okTransfer 83744 8,
    .okTransfer 40000000 1 ]

def sampleFinalEnv : CandidateEnv SampleState SampleTx Nat :=
  minerRun sampleExec (initEnv sampleInitState 30000000) sampleCandidates

def sampleOrdinaryHeader : BlockHeader Nat Nat :=
  assembleHeader sampleOps 30000000 7 sampleFinalEnv

def samplePrePolicyHeader : BlockHeader Nat Nat :=
  assembleHeader sampleOps 30000000 42 sampleFinalEnv

def sampleFreshCandidates : List SampleTx :=
  [ .okTransfer 83744 3,
    .registerPolicy 99 500000,
    .failDirty 888 1 ]

def sampleFreshEnv : CandidateEnv SampleState SampleTx Nat :=
  minerRun sampleExec (initEnv sampleInitState 30000000) sampleFreshCandidates

def sampleFreshPolicyHeader : BlockHeader Nat Nat :=
  assembleHeader sampleOps 30000000 99 sampleFreshEnv

example : processAndValidate sampleExec sampleOps sampleInitState
    { sampleOrdinaryHeader with gasUsed := 0 } [.failDirty 999 123] =
    .error .executionFailed := by decide

example : processAndValidate sampleExec sampleOps sampleInitState
    { sampleOrdinaryHeader with gasUsed := 1 } [] = .error .badGasUsed := by decide

theorem sampleParityAndValidation :
    importRun sampleExec sampleInitState 30000000 sampleFinalEnv.txs =
      some ⟨sampleFinalEnv.state, sampleFinalEnv.gasPool, sampleFinalEnv.usedGas, sampleFinalEnv.receipts⟩ ∧
    processAndValidate sampleExec sampleOps sampleInitState sampleOrdinaryHeader sampleFinalEnv.txs =
      .ok (sampleOps.finalize sampleFinalEnv.state 7) := by
  exact ⟨minerImportParity sampleExec sampleExec (refinesSelf sampleExec)
           sampleInitState 30000000 sampleCandidates,
         sealedBlockPassesValidateState sampleExec sampleExec (refinesSelf sampleExec)
           sampleOps sampleInitState 30000000 7 sampleCandidates (by decide)⟩

theorem samplePreExistingPolicyRejected :
    processAndValidate sampleExec sampleOps sampleInitState samplePrePolicyHeader sampleFinalEnv.txs =
      .error .policyCoinbase := by
  decide

theorem sampleFreshPolicyRejected :
    processAndValidate sampleExec sampleOps sampleInitState sampleFreshPolicyHeader sampleFreshEnv.txs =
      .error .policyCoinbase := by
  decide

def samplePivotBatch : List (FetchItem Nat) :=
  [⟨62, 1062⟩, ⟨63, 1063⟩, ⟨64, 1064⟩, ⟨65, 1065⟩, ⟨66, 1066⟩]

theorem samplePivotSplitExact :
    (splitAroundPivot 64 samplePivotBatch).before = [⟨62, 1062⟩, ⟨63, 1063⟩] ∧
    (splitAroundPivot 64 samplePivotBatch).pivot = some ⟨64, 1064⟩ ∧
    (splitAroundPivot 64 samplePivotBatch).after = [⟨65, 1065⟩, ⟨66, 1066⟩] := by
  decide

def sampleCheckpoint : TrustedCheckpoint := ⟨10, 0xabc123⟩

theorem sampleCheckpointCases :
    checkpointHeight sampleCheckpoint = 360447 ∧
    syncCheckpoint .nonRelease ⟨some true, some sampleCheckpoint, none⟩ ⟨none, none⟩ =
      .ok (some sampleCheckpoint) ∧
    syncCheckpoint .release ⟨some false, none, none⟩ ⟨none, none⟩ =
      .error .checkpointConfiguredInRelease ∧
    checkCheckpointChallenge sampleCheckpoint.sectionHead true [⟨360447, 0xdead⟩] =
      .rejectHashMismatch ∧
    checkCheckpointChallenge sampleCheckpoint.sectionHead true [⟨360447, 0xabc123⟩] =
      .accept := by
  decide

end Ghost.Miner

#print axioms Ghost.Miner.observedRollbacksClean
#print axioms Ghost.Miner.observedParityClean
#print axioms Ghost.Miner.observedPolicyCoinbaseClean
#print axioms Ghost.Miner.sampleParityAndValidation
#print axioms Ghost.Miner.samplePreExistingPolicyRejected
#print axioms Ghost.Miner.sampleFreshPolicyRejected
#print axioms Ghost.Miner.samplePivotSplitExact
#print axioms Ghost.Miner.sampleCheckpointCases

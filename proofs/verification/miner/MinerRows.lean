-- Observed miner rollback, import parity and policy-coinbase rows from the selected node.
namespace Ghost.Miner

structure RollbackRow where
  scenario : Nat
  step : Nat
  txKind : Nat
  preGasPool : Nat
  postGasPool : Nat
  preGasUsed : Nat
  postGasUsed : Nat
  rootPreserved : Bool
  txsPreserved : Bool
  receiptsPreserved : Bool
  deriving DecidableEq, Repr

structure ParityRow where
  scenario : Nat
  candidates : Nat
  accepted : Nat
  failed : Nat
  gasLimit : Nat
  minerGasUsed : Nat
  importGasUsed : Nat
  minerGasPool : Nat
  importGasPool : Nat
  minerReceipts : Nat
  importReceipts : Nat
  stateRootMatch : Bool
  receiptRootMatch : Bool
  validatePassed : Bool
  deriving DecidableEq, Repr

structure PolicyCoinbaseRow where
  caseId : Nat
  preExistingPolicy : Bool
  createdInBlock : Bool
  blockAccepted : Bool
  errPolicyCoinbase : Bool
  deriving DecidableEq, Repr

def observedRollbacks : List RollbackRow := [
  ⟨2, 0, 0, 30000000, 30000000, 0, 0, true, true, true⟩,
  ⟨2, 1, 0, 30000000, 30000000, 0, 0, true, true, true⟩,
  ⟨2, 2, 0, 30000000, 30000000, 0, 0, true, true, true⟩,
  ⟨3, 1, 1, 29916256, 29916256, 83744, 83744, true, true, true⟩,
  ⟨3, 3, 2, 29832512, 29832512, 167488, 167488, true, true, true⟩,
  ⟨4, 1, 1, 3385208, 3385208, 26614792, 26614792, true, true, true⟩,
  ⟨5, 1, 0, 3385208, 3385208, 26614792, 26614792, true, true, true⟩,
  ⟨6, 0, 3, 30000000, 30000000, 0, 0, true, true, true⟩
]

def observedParity : List ParityRow := [
  ⟨0, 0, 0, 0, 30000000, 0, 0, 30000000, 30000000, 0, 0, true, true, true⟩,
  ⟨1, 2, 2, 0, 30000000, 167488, 167488, 29832512, 29832512, 2, 2, true, true, true⟩,
  ⟨2, 4, 1, 3, 30000000, 83744, 83744, 29916256, 29916256, 1, 1, true, true, true⟩,
  ⟨3, 4, 2, 2, 30000000, 167488, 167488, 29832512, 29832512, 2, 2, true, true, true⟩,
  ⟨4, 3, 2, 1, 30000000, 26698536, 26698536, 3301464, 3301464, 2, 2, true, true, true⟩,
  ⟨5, 3, 2, 1, 30000000, 26698536, 26698536, 3301464, 3301464, 2, 2, true, true, true⟩,
  ⟨6, 3, 2, 1, 30000000, 26698536, 26698536, 3301464, 3301464, 2, 2, true, true, true⟩
]

def observedPolicyCoinbase : List PolicyCoinbaseRow := [
  ⟨0, false, false, true, false⟩,
  ⟨1, true, false, false, true⟩,
  ⟨2, false, true, false, true⟩
]

def observedMiningHolds : List (Nat × Option Nat × Option Bool × Bool × Bool × Bool) := [
  (6777973, none, none, true, true, true),
  (6777973, none, some false, true, false, true),
  (6777973, none, some true, true, true, true),
  (6777973, some 0, none, true, true, true),
  (6777973, some 0, some false, true, false, true),
  (6777973, some 0, some true, true, true, true),
  (6777973, some 1, none, false, true, true),
  (6777973, some 1, some false, false, false, false),
  (6777973, some 1, some true, false, true, true),
  (6777973, some 3, none, false, true, true),
  (6777973, some 3, some false, false, false, false),
  (6777973, some 3, some true, false, true, true),
  (6777972, none, none, false, false, false),
  (6777972, none, some false, false, false, false),
  (6777972, none, some true, false, true, true),
  (6777972, some 0, none, true, false, true),
  (6777972, some 0, some false, true, false, true),
  (6777972, some 0, some true, true, true, true),
  (6777972, some 1, none, false, false, false),
  (6777972, some 1, some false, false, false, false),
  (6777972, some 1, some true, false, true, true),
  (6777972, some 3, none, false, false, false),
  (6777972, some 3, some false, false, false, false),
  (6777972, some 3, some true, false, true, true),
  (6777971, none, none, false, false, false),
  (6777971, none, some false, false, false, false),
  (6777971, none, some true, false, false, false),
  (6777971, some 0, none, false, false, false),
  (6777971, some 0, some false, false, false, false),
  (6777971, some 0, some true, false, false, false),
  (6777971, some 1, none, false, false, false),
  (6777971, some 1, some false, false, false, false),
  (6777971, some 1, some true, false, false, false),
  (6777971, some 3, none, false, false, false),
  (6777971, some 3, some false, false, false, false),
  (6777971, some 3, some true, false, false, false),
  (1337, none, none, false, false, false),
  (1337, none, some false, false, false, false),
  (1337, none, some true, false, false, false),
  (1337, some 0, none, false, false, false),
  (1337, some 0, some false, false, false, false),
  (1337, some 0, some true, false, false, false),
  (1337, some 1, none, false, false, false),
  (1337, some 1, some false, false, false, false),
  (1337, some 1, some true, false, false, false),
  (1337, some 3, none, false, false, false),
  (1337, some 3, some false, false, false, false),
  (1337, some 3, some true, false, false, false)
]

end Ghost.Miner

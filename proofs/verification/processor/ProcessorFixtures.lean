import ProcessorOutcome

namespace Ghost.Processor
open Ghost.TxGate

-- Stateful fixtures for the recorder. Labels 1 and 3 name the two
-- distinct complete bindings reconstructed by the node at the root.
inductive Fixture where
  | pay0 | revert1 | pay2 | gap | badMessage | legacy | direct
  | coin | data | policy | action | bundle
  | bind1 | bind3 | root1 | root3 | root13 | root31
deriving DecidableEq, Repr

structure Observation where
  failure : Option Failure
  out : Output
  lastContext : Option Nat
  finalized : Nat
deriving DecidableEq, Repr

structure Row where
  byTime : Bool
  withdrawals : Nat
  calls : List Fixture
  result : Observation
deriving DecidableEq, Repr

-- The fixture charges are specific to these two contracts and this
-- account scheme. They supply the handler's cumulative gas observation.
def fixtureTx (i gas nonce : Nat) (f : Fixture) : Tx :=
  let logs := [100 * i + 11, 100 * i + 12]
  let ok := fun kind => 512 * i + 2 * kind + 1
  let pay (n : Nat) : Tx :=
    { kind := nodeGhostAccountTxType, receipt := ok nodeGhostAccountTxType,
      logs, gasAfter := gas + 85262, handlerOK := nonce == n }
  let bind (n : Nat) : Tx :=
    { kind := nodeGhostBindingTxType, receipt := ok nodeGhostBindingTxType,
      logs, gasAfter := gas + 43542, handlerOK := nonce == n, atRoot := n, current := n }
  let root (bs : List Nat) : Tx :=
    { kind := nodeGhostPublicRootTxType, receipt := ok nodeGhostPublicRootTxType,
      gasAfter := gas, claimed := bs }
  let refused (k : Nat) : Tx := { kind := k, handlerOK := false }
  match f with
  | .pay0 => pay 0
  | .pay2 => pay 2
  | .revert1 => { pay 1 with receipt := 512 * i + 2 * nodeGhostAccountTxType,
                              logs := [], gasAfter := gas + 83750 }
  | .gap => pay 5
  | .badMessage => { kind := nodeGhostAccountTxType, messageOK := false }
  | .legacy => { kind := nodeLegacyTxType }
  | .direct => { kind := nodeGhostDirectRevealTxType }
  | .coin => refused nodeGhostRevealTxType
  | .data => refused nodeGhostDataRevealTxType
  | .policy => refused nodeGhostPolicyRevealTxType
  | .action => refused nodeGhostPolicyActionTxType
  | .bundle => refused nodeGhostBundleTxType
  | .bind1 => bind 1
  | .bind3 => bind 3
  | .root1 => root [1]
  | .root3 => root [3]
  | .root13 => root [1, 3]
  | .root31 => root [3, 1]

def materialize (i gas nonce : Nat) : List Fixture → List Tx
  | [] => []
  | f :: xs =>
    let tx := fixtureTx i gas nonce f
    let next := if tx.kind == nodeGhostPublicRootTxType then nonce else nonce + 1
    tx :: materialize (i + 1) tx.gasAfter next xs

def replay (row : Row) : Observation :=
  let b : Block := { withdrawals := row.withdrawals, byTime := row.byTime }
  let report := process b (materialize 0 0 0 row.calls)
  ⟨report.failure, report.out, report.contexts.getLast?, report.finalized⟩

end Ghost.Processor

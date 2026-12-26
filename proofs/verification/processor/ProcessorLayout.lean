-- Generated from the selected Go AST by project.go.
import ProcessorSpec

namespace Ghost.Processor
open Ghost.TxGate

def nodePlan (t : Nat) : Option Plan :=
  if !admittedTxType t then none
  else if t == nodeGhostPublicRootTxType then some ⟨.publicRoot, .chainAndScan, false⟩
  else if t == nodeGhostBindingTxType then some ⟨.binding, .chain, true⟩
  else if t == nodeGhostBundleTxType then some ⟨.bundle, .chain, true⟩
  else if isGhostRevealType t then some ⟨(if t == nodeGhostPolicyActionTxType then .policyAction else .reveal), .chain, true⟩
  else some ⟨.accountMsg, .account, true⟩

def nodeAppend (a : Output) (t : Tx) : Output :=
  { receipts := a.receipts ++ [t.receipt]
    logs := a.logs ++ (if (nodePlan t.kind).any Plan.copyLogs then t.logs else [])
    gas := t.gasAfter }

def nodeComplete (ready : Bool) (b : Block) (out : Output) : Report :=
  if !ready then { failure := some .unfinished }
  else if decide (b.withdrawals > 0) && !(b.byTime || b.byHeight) then { failure := some .withdrawals }
  else { out, finalized := 1 }

def nodeScan : List Tx → Option (List Nat)
  | [] => some []
  | tx :: xs =>
    if tx.kind == nodeGhostPublicRootTxType then none
    else if tx.kind == nodeGhostBindingTxType then (nodeScan xs).map (tx.atRoot :: ·)
    else nodeScan xs

def nodeInstall (c : Cursor) (xs : List Tx) (listed : List Nat) : Option Cursor :=
  if c == .empty && !listed.isEmpty && nodeScan xs == some listed then
    some (.loaded listed 0)
  else none

def nodeConsume (c : Cursor) (current : Nat) : Option Cursor :=
  match c with
  | .empty => none
  | .loaded bs n =>
    if n ≥ bs.length then none
    else if bs[n]? == some current then some (.loaded bs (n + 1)) else none

def nodeReady : Cursor → Bool
  | .empty => true
  | .loaded bs n => n == bs.length

structure BindingStore where
  bindings : Option (List Nat)
  next : Nat
deriving DecidableEq, Repr

def nodeStoreInstall (s : BindingStore) (xs : List Tx) (listed : List Nat) :
    Option BindingStore :=
  if s.bindings.isSome then none
  else if listed.length < 1 then none
  else if nodeScan xs == some listed then some {s with bindings := some listed}
  else none

def nodeStoreConsume (s : BindingStore) (current : Nat) : Option BindingStore :=
  match s.bindings with
  | none => none
  | some bs =>
    if s.next ≥ bs.length then none
    else if bs[s.next]? == some current then some {s with next := s.next + 1} else none

def nodeStoreReady (s : BindingStore) : Bool :=
  match s.bindings with
  | none => true
  | some bs => s.next == bs.length

end Ghost.Processor

import BindingGas

namespace Ghost.BindingFlow

open Ghost.BlockSettlement (entry Record records gas cost)
open Ghost.Registry (Verifier Root Binding)
open Ghost.TxGate (nodeGhostBindingTxType nodeGhostPublicRootTxType)
open Ghost.Processor (Tx Block Event)

-- Labels stand for observed byte sequences. The distinct receipt encoders
-- keep the root type separate from the account messages that follow it.
structure Labels where
  binding : Binding → Nat
  rootReceipt : Nat
  receipt : Record → Nat

def rootTx (labels : Labels) (root : Root) : Tx :=
  {kind := nodeGhostPublicRootTxType, receipt := labels.rootReceipt,
    claimed := root.items.map labels.binding}

def action (labels : Labels) (digest : Hash) (root : Root) (base before : Nat) (r : Row) : Tx :=
  let receipt := entry before (transfer base r)
  {kind := nodeGhostBindingTxType, receipt := labels.receipt receipt,
    gasAfter := receipt.cumulative,
    atRoot := labels.binding (Registry.atRoot root.snapshot (payment digest r)),
    current := labels.binding (Registry.node (payment digest r))}

def actions (labels : Labels) (digest : Hash) (root : Root) (base : Nat) :
    Nat → List Row → List Tx
  | _, [] => []
  | before, r :: rs =>
    action labels digest root base before r ::
      actions labels digest root base (before + cost (transfer base r)) rs

def body (labels : Labels) (digest : Hash) (root : Root) (base : Nat) (rs : List Row) :=
  rootTx labels root :: actions labels digest root base 0 rs

variable {digest : Hash} {verify : Verifier} {network : Nat} {rescue : Bool}
    {root : Root} {n : Nonces} {rs : List Row}
    (labels : Labels) (base : Nat)

theorem actionCount (digest : Hash) (root : Root) (before : Nat) (a : List Row) :
    (actions labels digest root base before a).length = a.length := by
  induction a generalizing before with
  | nil => rfl
  | cons r a ih => simp [actions,ih]

theorem length (digest : Hash) (root : Root) (rs : List Row) :
    (body labels digest root base rs).length = rs.length + 1 := by
  simp [body,actionCount]

theorem guards (digest : Hash) (root : Root) (rs : List Row) :
    Processor.guards {} (body labels digest root base rs) := by
  have tail (a : List Row) (before : Nat) :
      Processor.guards {} (actions labels digest root base before a) := by
    induction a generalizing before with
    | nil => simp [Processor.guards,actions]
    | cons r a ih =>
      intro t mem
      rcases List.mem_cons.mp mem with h | rest
      · subst t
        exact ⟨rfl,rfl⟩
      · exact ih _ _ rest
  intro t mem
  rcases List.mem_cons.mp mem with h | rest
  · subst t
    exact ⟨rfl,rfl⟩
  · exact tail rs 0 _ rest

variable (ok : Admitted digest verify network rescue root n rs)
include ok

theorem bindings (r : Row) (mem : r ∈ rs) :
    Registry.atRoot root.snapshot (payment digest r) = (payment digest r).carried ∧
    Registry.node (payment digest r) = (payment digest r).carried := by
  obtain ⟨active,stored⟩ := orderedKeys ok r mem
  refine ⟨?_,active.1.symm⟩
  rw [active.1]
  simp [Registry.atRoot,Registry.node,payment,stored]

theorem queue (a : List Row) (before : Nat) (part : ∀ r ∈ a, r ∈ rs) :
    let ts := actions labels digest root base before a
    let bs := a.map fun r => labels.binding (payment digest r).carried
    Processor.reconstructed ts = bs ∧ Processor.events ts = bs.map Event.binding := by
  induction a generalizing before with
  | nil => exact ⟨rfl,rfl⟩
  | cons r a ih =>
    have same := bindings ok r (part r (by simp))
    have tail := ih (before + cost (transfer base r)) (fun t h => part t (List.mem_cons_of_mem _ h))
    simp only [actions,Processor.reconstructed,Processor.events,action,
      List.map_cons,TxGate.nodeGhostPublicRootTxType,TxGate.nodeGhostBindingTxType,
      same.1,same.2,tail.1,tail.2]
    simp

theorem paired : Processor.paired (body labels digest root base rs) := by
  have tail := queue labels base ok rs 0 (fun _ h => h)
  have eq : root.items.map labels.binding =
      rs.map fun r => labels.binding (payment digest r).carried := by
    rw [projected ok,List.map_map]
    rfl
  have live : root.items.map labels.binding ≠ [] := by
    intro empty
    have pos := nonempty ok
    have l := congrArg List.length empty
    rw [eq,List.length_map,List.length_nil] at l
    omega
  refine .inr ?_
  simp [body,Processor.events,Processor.reconstructed,rootTx,
    TxGate.nodeGhostPublicRootTxType,TxGate.nodeGhostBindingTxType,
    tail.1,tail.2,←eq,live]

theorem processorSuccess :
    (Processor.process {} (body labels digest root base rs)).failure = none := by
  exact (Processor.processIff _ _).mpr
    ⟨.inl rfl,guards labels base digest root rs,paired labels base ok⟩

#print axioms actionCount
#print axioms length
#print axioms guards
#print axioms bindings
#print axioms queue
#print axioms paired
#print axioms processorSuccess

end Ghost.BindingFlow

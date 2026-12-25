import ProcessorRun

namespace Ghost.Processor
open Ghost.TxGate

inductive Event where
  | root (listed : List Nat)
  | binding (current : Nat)
deriving DecidableEq, Repr

def Event.isRoot : Event → Bool
  | .root _ => true
  | .binding _ => false

-- Preserve order and multiplicity, including repeated equal bindings.
def events : List Tx → List Event
  | [] => []
  | t :: xs =>
    if t.kind = nodeGhostPublicRootTxType then .root t.claimed :: events xs
    else if t.kind = nodeGhostBindingTxType then .binding t.current :: events xs
    else events xs

def reconstructed : List Tx → List Nat
  | [] => []
  | t :: xs =>
    if t.kind = nodeGhostBindingTxType then t.atRoot :: reconstructed xs
    else reconstructed xs

def paired (xs : List Tx) : Prop :=
  (events xs = [] ∧ reconstructed xs = []) ∨
  (reconstructed xs ≠ [] ∧
   events xs = .root (reconstructed xs) :: (reconstructed xs).map Event.binding)

def guards (b : Block) (xs : List Tx) : Prop :=
  ∀ t ∈ xs, eligible b t = true ∧ t.handlerOK = true

theorem scanExact (xs : List Tx) :
    nodeScan xs = if (events xs).any Event.isRoot then none else some (reconstructed xs) := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    by_cases hr : t.kind = nodeGhostPublicRootTxType
    · simp [nodeScan, events, hr, Event.isRoot]
    by_cases hb : t.kind = nodeGhostBindingTxType
    · simp only [nodeScan, events, reconstructed, beq_iff_eq, if_neg hr, if_pos hb, ih,
        List.any_cons, Event.isRoot, Bool.false_or]
      split <;> rfl
    · simp [nodeScan, events, hr, hb, reconstructed, ih]

theorem noRootInBindings (bs : List Nat) :
    (bs.map Event.binding).any Event.isRoot = false := by
  induction bs <;> simp [Event.isRoot, *]

theorem installExact (xs : List Tx) (bs : List Nat) (d : Cursor) :
    nodeInstall .empty xs bs = some d ↔
      bs ≠ [] ∧ nodeScan xs = some bs ∧ d = .loaded bs 0 := by
  cases bs with
  | nil => simp [nodeInstall]
  | cons v vs =>
    by_cases h : nodeScan xs = some (v :: vs)
    · simp [nodeInstall, h, eq_comm]
    · simp [nodeInstall, h]

theorem consumeExact (bs : List Nat) (i current : Nat) (d : Cursor) :
    nodeConsume (.loaded bs i) current = some d ↔
      bs[i]? = some current ∧ d = .loaded bs (i + 1) := by
  simp only [nodeConsume]
  split
  · rename_i h
    simp [List.getElem?_eq_none h]
  · simp only [beq_iff_eq]
    split
    · rename_i ok
      simp [ok, eq_comm]
    · rename_i bad
      simp [bad]

theorem pairedRoot (t : Tx) (xs : List Tx) (hr : t.kind = nodeGhostPublicRootTxType) :
    paired (t :: xs) ↔
      t.claimed ≠ [] ∧ nodeScan xs = some t.claimed ∧
      events xs = t.claimed.map Event.binding := by
  have hb : t.kind ≠ nodeGhostBindingTxType := by rw [hr]; decide
  simp only [paired, events, reconstructed, if_pos hr, if_neg hb, List.cons_ne_nil,
    false_and, false_or, List.cons.injEq, Event.root.injEq]
  rw [scanExact]
  constructor
  · rintro ⟨nonempty, eq, order⟩
    rw [eq, order, noRootInBindings]
    exact ⟨nonempty, rfl, rfl⟩
  · rintro ⟨nonempty, scan, order⟩
    rw [order, noRootInBindings] at scan
    have eq : reconstructed xs = t.claimed := Option.some.inj scan
    rw [eq]
    exact ⟨nonempty, rfl, order⟩

-- With a root installed, success is equivalent to consuming exactly
-- the remaining suffix. The next index must advance by one at a match.
theorem loadedIff (b : Block) (xs : List Tx) (bs : List Nat) (i : Nat)
    (bound : i ≤ bs.length) (w : withdrawalsAllowed b) (g : guards b xs) :
    passes b (.loaded bs i) xs ↔ events xs = (bs.drop i).map Event.binding := by
  induction xs generalizing i with
  | nil =>
    simp [passes, nodeReady, events, w]
    omega
  | cons t xs ih =>
    have gs : guards b xs := fun x hx => g x (List.mem_cons_of_mem t hx)
    obtain ⟨ok, runs⟩ := g t (by simp)
    simp only [passes, ok, runs, true_and, transition, events]
    by_cases hr : t.kind = nodeGhostPublicRootTxType
    · cases bs.drop i <;> simp [hr, nodeInstall]
    by_cases hb : t.kind = nodeGhostBindingTxType
    · by_cases hi : i < bs.length
      · have tail := ih (i + 1) hi gs
        rw [List.drop_eq_getElem_cons hi]
        simp only [if_neg hr, if_pos hb, consumeExact, List.getElem?_eq_getElem hi,
          Option.some.injEq, and_assoc, exists_and_left, exists_eq_left, tail,
          List.map_cons, List.cons.injEq, Event.binding.injEq]
        rw [eq_comm (a := t.current)]
      · have eq : bs.length = i := by omega
        subst i
        simp only [if_neg hr, if_pos hb]
        simp [nodeConsume]
    · simp [hr, hb, ih i bound gs]

theorem emptyIff (b : Block) (xs : List Tx) (w : withdrawalsAllowed b) (g : guards b xs) :
    passes b .empty xs ↔ paired xs := by
  induction xs with
  | nil => simp [passes, nodeReady, w, paired, events, reconstructed]
  | cons t xs ih =>
    have gs : guards b xs := fun x hx => g x (List.mem_cons_of_mem t hx)
    obtain ⟨ok, runs⟩ := g t (by simp)
    simp only [passes, ok, runs, true_and, transition]
    by_cases hr : t.kind = nodeGhostPublicRootTxType
    · rw [pairedRoot t xs hr]
      simp [hr, installExact, loadedIff b xs t.claimed 0 (Nat.zero_le _) w gs, and_assoc]
    by_cases hb : t.kind = nodeGhostBindingTxType
    · simp only [paired, events, if_neg hr, if_pos hb]
      simp [nodeConsume]
    · simp [hr, hb, ih gs, paired, events, reconstructed]

-- A declarative characterization of complete execution for any length.
-- No root may occur among ordinary transactions unless it precedes a
-- nonempty list with the same bindings at both state observations.
theorem processIff (b : Block) (xs : List Tx) :
    (process b xs).failure = none ↔ withdrawalsAllowed b ∧ guards b xs ∧ paired xs := by
  rw [process, successIff]
  constructor
  · intro h
    obtain ⟨w, checks⟩ := successGuards b .empty xs h
    have g : guards b xs := by
      intro t ht
      obtain ⟨ha, runs, pre⟩ := checks t ht
      exact ⟨Bool.and_eq_true_iff.mpr ⟨ha, pre⟩, runs⟩
    exact ⟨w, g, (emptyIff _ _ w g).mp h⟩
  · rintro ⟨w, g, hp⟩
    exact (emptyIff _ _ w g).mpr hp

end Ghost.Processor

#print axioms Ghost.Processor.scanExact
#print axioms Ghost.Processor.noRootInBindings
#print axioms Ghost.Processor.installExact
#print axioms Ghost.Processor.consumeExact
#print axioms Ghost.Processor.pairedRoot
#print axioms Ghost.Processor.loadedIff
#print axioms Ghost.Processor.emptyIff
#print axioms Ghost.Processor.processIff

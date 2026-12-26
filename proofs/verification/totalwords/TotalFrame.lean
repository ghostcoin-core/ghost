import TotalPersistence

namespace Ghost.TotalWords

def externalKey (k : StorageWord) : Prop :=
  k ≠ slot totalIn ∧ k ≠ slot totalOut ∧ k ≠ slot totalEscrow

def frame (s t : Store) : Prop :=
  (atAccount s).nonce ≤ (atAccount t).nonce ∧
  (atAccount t).nonce ≤ max 1 (atAccount s).nonce ∧
  ∀ k, externalKey k → (atAccount s).cells k = (atAccount t).cells k

theorem sameFrame (s : Store) : frame s s :=
  ⟨Nat.le_refl _, Nat.le_max_right _ _, fun _ _ => rfl⟩

theorem combineFrame {s t u : Store} (first : frame s t) (last : frame t u) : frame s u := by
  refine ⟨Nat.le_trans first.1 last.1, ?_, fun k hk =>
    (first.2.2 k hk).trans (last.2.2 k hk)⟩
  have b := first.2.1
  have c := last.2.1
  omega

theorem addFrame (s : Store) (i : Limb) (v : Counter) (a : Account)
    (ok : addTotal s i v = some a) (inside : i = totalIn ∨ i = totalOut ∨ i = totalEscrow) :
    frame s (some a) := by
  obtain ⟨_, n, keep⟩ := addOk _ _ _ _ ok
  change (atAccount s).nonce ≤ a.nonce ∧ a.nonce ≤ max 1 (atAccount s).nonce ∧ _
  rw [n]
  refine ⟨Nat.le_max_right _ _, Nat.le_refl _, ?_⟩
  intro k hk
  apply (keep k _).symm
  rcases inside with rfl | rfl | rfl
  · exact hk.1
  · exact hk.2.1
  · exact hk.2.2

theorem actionFrame (s : Store) (p : Posting) (a : Account) (ok : action s p = some a) :
    frame s (some a) := by
  cases p <;> simp only [action] at ok
  · exact addFrame _ _ _ _ ok (.inl rfl)
  · exact addFrame _ _ _ _ ok (.inr (.inl rfl))
  · exact addFrame _ _ _ _ ok (.inr (.inr rfl))
  · obtain ⟨_, n, keep⟩ := subOk _ _ _ _ ok
    exact ⟨Nat.le_of_eq n.symm, Nat.le_trans (Nat.le_of_eq n) (Nat.le_max_right _ _),
      fun k hk => (keep k hk.2.2).symm⟩

theorem programFrame (s t : Store) (ps : List Posting) (ok : execute s ps = some t) :
    frame s t := by
  induction ps generalizing s with
  | nil => cases ok; exact sameFrame _
  | cons p ps ih =>
    obtain ⟨a, head, tail⟩ := Option.bind_eq_some_iff.mp ok
    exact combineFrame (actionFrame s p a head) (ih _ tail)

theorem committedFrame (s : Store) (ps : List Posting) (keep : Bool) :
    frame s (settle keep s ps) := by
  unfold settle
  split
  · cases ok : execute s ps with
    | none => exact sameFrame s
    | some t => exact programFrame s t ps ok
  · exact sameFrame s

theorem positiveStable {s : Store} (ps : List Posting) (keep : Bool)
    (positive : 0 < (atAccount s).nonce) :
    (atAccount (settle keep s ps)).nonce = (atAccount s).nonce := by
  obtain ⟨lo,hi,_⟩ := committedFrame s ps keep
  omega

#print axioms sameFrame
#print axioms combineFrame
#print axioms addFrame
#print axioms actionFrame
#print axioms programFrame
#print axioms committedFrame
#print axioms positiveStable

end Ghost.TotalWords

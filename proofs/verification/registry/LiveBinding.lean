namespace Ghost.Registry

/-- Addresses and 32-byte fields are abstract equality tokens. -/
structure Binding where
  account : Nat
  key : Nat
  message : Nat
deriving DecidableEq, Repr

/-- Recorded key and scheme are read at execution, separately from
    the registry view used for the earlier root. -/
structure Payment where
  carried : Binding
  hash : Nat
  recorded : Nat
  scheme : Nat
  declared : Nat
deriving DecidableEq, Repr

def node (p : Payment) : Binding := ⟨p.carried.account,p.recorded,p.hash⟩

def atRoot (snapshot : Nat → Nat) (p : Payment) : Binding :=
  ⟨p.carried.account,snapshot p.carried.account,p.hash⟩

def live (sunset : Option Nat) (blockNumber : Nat) : Bool :=
  match sunset with
  | none => true
  | some height => decide (blockNumber < height)

def schemeOk (rescue : Bool) (stored declared : Nat) : Bool :=
  (stored == 1 || stored == 3) && declared == stored && !(stored == 3 && !rescue)

def check (rescue : Bool) (p : Payment) : Bool :=
  p.scheme != 0 && (p.scheme == 1 || p.scheme == 3) &&
  p.recorded != 0 && p.recorded == p.carried.key && p.carried.message == p.hash &&
  p.declared == p.scheme && !(p.scheme == 3 && !rescue)

def Authorized (rescue : Bool) (p : Payment) : Prop :=
  p.carried = node p ∧ p.recorded ≠ 0 ∧ p.declared = p.scheme ∧
    (p.scheme = 1 ∨ (p.scheme = 3 ∧ rescue = true))

variable {rescue : Bool} {p : Payment}

theorem nodeEq : p.carried = node p ↔ p.recorded = p.carried.key ∧ p.carried.message = p.hash := by
  cases p with
  | mk carried hash key scheme declared =>
    cases carried
    simp [node,eq_comm]

theorem exactScheme {stored declared : Nat} :
    schemeOk rescue stored declared = true ↔ declared = stored ∧
      (stored = 1 ∨ (stored = 3 ∧ rescue = true)) := by
  cases rescue <;> simp [schemeOk] <;> omega

theorem exactKey : check rescue p = true ↔ Authorized rescue p := by
  rw [Authorized,nodeEq]
  cases rescue <;> simp [check] <;> omega

theorem noZero (h : check rescue p = true) : p.carried.key ≠ 0 := by
  obtain ⟨eq,ok,_⟩ := exactKey.mp h
  rw [eq]
  exact ok

theorem boundMessage (h : check rescue p = true) : p.carried.message = p.hash :=
  (nodeEq.mp (exactKey.mp h).1).2

theorem noSubstitution (h : check rescue p = true) :
    p.carried.key = p.recorded ∧ p.declared = p.scheme :=
  ⟨(nodeEq.mp (exactKey.mp h).1).1.symm,(exactKey.mp h).2.2.1⟩

theorem noRescue {h n : Nat} (after : h ≤ n) (ok : check (live (some h) n) p = true) :
    p.scheme = 1 := by
  rcases (exactKey.mp ok).2.2.2 with one|rescue
  · exact one
  · simp [live, Nat.not_lt.mpr after] at rescue

theorem beforeSunset {h n : Nat} (before : n < h) :
    check (live (some h) n) p = check (live none n) p := by simp [live,before]

end Ghost.Registry

#print axioms Ghost.Registry.nodeEq
#print axioms Ghost.Registry.exactScheme
#print axioms Ghost.Registry.exactKey
#print axioms Ghost.Registry.noZero
#print axioms Ghost.Registry.boundMessage
#print axioms Ghost.Registry.noSubstitution
#print axioms Ghost.Registry.noRescue
#print axioms Ghost.Registry.beforeSunset

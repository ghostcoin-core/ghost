namespace Ghost.Display

/-- Only records marked sent or done in bounded-proof mode.
    The payment being observed stays fixed across rechecks. -/
structure Block where
  height : Nat
  hash : Nat
  deriving DecidableEq, Repr

abbrev Status := Option Block

structure View where
  top : Nat
  start : Nat
  hashAt : Nat → Nat

def holds (v : View) (b : Block) : Prop :=
  b.height ≤ v.top ∧ v.hashAt b.height = b.hash

instance (v : View) (b : Block) : Decidable (holds v b) := by
  unfold holds
  infer_instance

def keep (v : View) (old : Status) : Status :=
  old.filter fun b => decide (holds v b)

def fresh (v : View) (hint : Status) (confirmed : Bool) : Status :=
  hint.filter fun b => decide (v.start < b.height ∧ holds v b ∧ confirmed = true)

/-- A lost tip agreement or network change leaves no success.
    A matching old block takes precedence over any new hint. -/
structure Round where
  view : Option View
  hint : Status
  confirmed : Bool

def recheck (old : Status) (r : Round) : Status :=
  match r.view with
  | none => none
  | some v => (keep v old).or (fresh v r.hint r.confirmed)

theorem kept {old b v} : keep v old = some b ↔ old = some b ∧ holds v b := by
  simp [keep, Option.filter_eq_some_iff]

theorem renewed {b v h good} : fresh v h good = some b ↔
    h = some b ∧ v.start < b.height ∧ holds v b ∧ good = true := by
  simp [fresh, Option.filter_eq_some_iff]

theorem lostView (old h good) : recheck old ⟨none,h,good⟩ = none := rfl

theorem sources {old b v h good} :
    recheck old ⟨some v,h,good⟩ = some b ↔
    (old = some b ∧ holds v b) ∨
    (keep v old = none ∧ h = some b ∧ v.start < b.height ∧ holds v b ∧ good = true) := by
  rw [← kept, ← renewed]
  unfold recheck
  cases k : keep v old <;> simp [k]

theorem selected {old b r} (done : recheck old r = some b) :
    ∃ v, r.view = some v ∧ holds v b := by
  obtain ⟨_|v,h,g⟩ := r
  · contradiction
  refine ⟨v,rfl,?_⟩
  rcases sources.mp done with ⟨_,hv⟩ | ⟨_,_,_,hv,_⟩ <;> exact hv

theorem stable {old b v h good} (was : old = some b) (still : holds v b) :
    recheck old ⟨some v,h,good⟩ = some b := sources.mpr (.inl ⟨was,still⟩)

theorem moved {old b r} (done : recheck old r = some b) (change : old ≠ some b) :
    r.hint = some b ∧ r.confirmed = true ∧ ∃ v, r.view = some v ∧
      v.start < b.height ∧ holds v b ∧ keep v old = none := by
  obtain ⟨_|v,h,g⟩ := r
  · contradiction
  rcases sources.mp done with ⟨eq,_⟩ | ⟨k,a,low,sel,yes⟩
  · exact False.elim (change eq)
  exact ⟨a,yes,v,rfl,low,sel,k⟩

theorem retired {old b v h good} (gone : ¬holds v b) :
    recheck old ⟨some v,h,good⟩ ≠ some b := by
  intro d
  obtain ⟨_,e,p⟩ := selected d
  exact gone ((Option.some.inj e).symm ▸ p)

theorem fork {old b v h good} (changed : v.hashAt b.height ≠ b.hash) :
    recheck old ⟨some v,h,good⟩ ≠ some b :=
  retired fun x => changed x.2

theorem shortened {old b v h good} (short : v.top < b.height) :
    recheck old ⟨some v,h,good⟩ ≠ some b :=
  retired fun x => Nat.not_le_of_gt short x.1

theorem missing {old b r} (mismatch : old ≠ some b) (missing : r.hint ≠ some b) :
    recheck old r ≠ some b := fun d => missing (moved d mismatch).1

theorem noEvidence {old b r} (mismatch : old ≠ some b) (failed : r.confirmed = false) :
    recheck old r ≠ some b := by
  intro d
  have yes := (moved d mismatch).2.1
  simp [failed] at yes

theorem beforeStart {b v h g} (tooEarly : b.height ≤ v.start) :
    recheck none ⟨some v,h,g⟩ ≠ some b := by
  intro d
  rcases sources.mp d with ⟨x,_⟩ | ⟨_,_,low,_⟩
  · contradiction
  exact Nat.not_lt_of_ge tooEarly low

end Ghost.Display

#print axioms Ghost.Display.kept
#print axioms Ghost.Display.renewed
#print axioms Ghost.Display.lostView
#print axioms Ghost.Display.sources
#print axioms Ghost.Display.selected
#print axioms Ghost.Display.stable
#print axioms Ghost.Display.moved
#print axioms Ghost.Display.retired
#print axioms Ghost.Display.fork
#print axioms Ghost.Display.shortened
#print axioms Ghost.Display.missing
#print axioms Ghost.Display.noEvidence
#print axioms Ghost.Display.beforeStart

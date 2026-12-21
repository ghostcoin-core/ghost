import RootCoverage

namespace Ghost.Registry

inductive Event where
  | other
  | root (r : Root)
  | payment (p : Payment)

def roots : List Event → List Root
  | [] => []
  | .other :: es | .payment _ :: es => roots es
  | .root r :: es => r :: roots es

def payments : List Event → List Payment
  | [] => []
  | .other :: es | .root _ :: es => payments es
  | .payment p :: es => p :: payments es

def collect : List Event → Option (List Payment)
  | [] => some []
  | .other :: es => collect es
  | .root _ :: _ => none
  | .payment p :: es => (collect es).map (p :: ·)

def process (verify : Verifier) (chain : Nat) (rescue : Bool) : List Event → Bool
  | [] => true
  | .other :: es => process verify chain rescue es
  | .payment _ :: _ => false
  | .root r :: es =>
    match collect es with
    | none => false
    | some ps => accept verify chain rescue r ps

variable {verify : Verifier} {chain : Nat} {rescue : Bool} {es : List Event}

theorem listExactly (events : List Event) :
    collect events = if (roots events).isEmpty then some (payments events) else none := by
  induction events with
  | nil => rfl
  | cons e tail ih =>
    cases e <;> simp only [collect,roots,payments,ih]
    · rfl
    · split <;> rfl

theorem oneRoot (h : process verify chain rescue es = true) :
    (roots es = [] ∧ payments es = []) ∨
    (∃ r, roots es = [r] ∧ Covered verify chain rescue r (payments es)) := by
  induction es with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | cons e tail ih =>
    cases e with
    | other => exact ih h
    | payment p => contradiction
    | root r =>
      rw [process,listExactly] at h
      split at h
      next => contradiction
      next off =>
        simp at off
        rw [←off.2] at h
        exact Or.inr ⟨r,by rw [roots,off.1],coverage.mp h⟩

theorem paymentCovered (h : process verify chain rescue es = true)
    (i : Nat) (le : i < (payments es).length) :
    ∃ r, roots es = [r] ∧ r.items[i]? = some (payments es)[i].carried ∧
      verify chain r.items = true ∧ Authorized rescue (payments es)[i] ∧
      r.snapshot (payments es)[i].carried.account = (payments es)[i].recorded := by
  rcases oneRoot h with ⟨_,empty⟩|⟨r,single,cov⟩
  · simp [empty] at le
  exact ⟨r,single,(forEach (coverage.mpr cov) i le).1,cov.attested,
    cov.keys _ (List.getElem_mem le)⟩

theorem noRepeated (h : process verify chain rescue es = true) : (roots es).length ≤ 1 := by
  rcases oneRoot h with ⟨eq,_⟩|⟨_,eq,_⟩ <;> simp [eq]

theorem noOmission (h : process verify chain rescue es = true)
    (absent : roots es = []) : payments es = [] := by
  rcases oneRoot h with ⟨_,eq⟩|⟨_,eq,_⟩
  · exact eq
  simp [absent] at eq

theorem noEmpty (h : process verify chain rescue es = true)
    (absent : payments es = []) : roots es = [] := by
  rcases oneRoot h with ⟨eq,_⟩|⟨_,_,cov⟩
  · exact eq
  have := cov.nonempty
  simp [absent] at this

end Ghost.Registry

#print axioms Ghost.Registry.listExactly
#print axioms Ghost.Registry.oneRoot
#print axioms Ghost.Registry.paymentCovered
#print axioms Ghost.Registry.noRepeated
#print axioms Ghost.Registry.noOmission
#print axioms Ghost.Registry.noEmpty

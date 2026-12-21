import LinkInsert

namespace Ghost.Links
open Opening

/-- Follow recorded positions, stopping before the closing link.
    Each counted edge is an actual step to a strictly larger key. -/
inductive Walk (ix : Index) : Nat → Nat → Nat → Nat → Nat → Prop where
  | stay {i x} (found : Entry ix i x) : Walk ix i x i x 0
  | advance {i c j y n} (found : ix i = some c) (larger : c.key < c.next)
      (rest : Walk ix c.nextIndex c.next j y n) : Walk ix i c.key j y (n+1)

variable {ix : Index} {i j k n m x y z : Nat}

theorem endpoints (path : Walk ix i x j y n) : Entry ix i x ∧ Entry ix j y := by
  induction path with
  | stay e => exact ⟨e,e⟩
  | advance found _ _ ih => exact ⟨⟨_,found,rfl⟩,ih.2⟩

theorem rises (path : Walk ix i x j y n) : x + n ≤ y := by
  induction path with
  | stay => omega
  | advance => omega

theorem join (first : Walk ix i x j y n) (second : Walk ix j y k z m) :
    Walk ix i x k z (m + n) := by
  induction first with
  | stay => exact second
  | advance e larger _ ih => exact .advance e larger (ih second)

theorem noLoop (path : Walk ix i x i y n) : n = 0 := by
  have eq := oneKey (endpoints path).1 (endpoints path).2
  have le := rises path
  omega

theorem distinct (path : Walk ix i x j y n) (steps : 0 < n) : i ≠ j ∧ x < y := by
  have le := rises path
  exact ⟨fun eq => by subst j; exact (Nat.ne_of_gt steps) (noLoop path),by omega⟩

theorem deterministic {t} (p : Walk ix i x j y n) (q : Walk ix i t k z n) :
    j = k ∧ y = z := by
  induction p generalizing k z t with
  | stay a =>
    cases q with
    | stay b => exact ⟨rfl,oneKey a b⟩
  | advance e _ _ ih =>
    cases q with
    | advance f _ rest =>
      rw [e] at f
      cases f
      exact ih rest

end Ghost.Links

#print axioms Ghost.Links.endpoints
#print axioms Ghost.Links.rises
#print axioms Ghost.Links.join
#print axioms Ghost.Links.noLoop
#print axioms Ghost.Links.distinct
#print axioms Ghost.Links.deterministic

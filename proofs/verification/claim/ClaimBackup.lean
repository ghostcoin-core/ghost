import ClaimRetained

namespace Ghost.Claim

-- Inputs to the browser comparison are normalized words. This models the
-- three selected positions, never a guarantee of full backup or storage.
structure Prompts where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq

def sorted (p : Prompts) := 1 ≤ p.a ∧ p.a < p.b ∧ p.b < p.c ∧ p.c ≤ 24

def asked (p : Prompts) (i : Nat) := i = p.a ∨ i = p.b ∨ i = p.c

abbrev Words := Nat → Nat

def check (p : Prompts) (w copy : Words) : Prop :=
  w p.a = copy p.a ∧ w p.b = copy p.b ∧ w p.c = copy p.c

def wrong (p : Prompts) (w copy : Words) :=
  [p.a, p.b, p.c].filter (fun i => decide (w i ≠ copy i))

theorem observed {p i w copy} :
    i ∈ wrong p w copy ↔ asked p i ∧ w i ≠ copy i := by
  simp [wrong, asked]

theorem passes {p w copy} : wrong p w copy = [] ↔ check p w copy := by
  simp [wrong, check, List.filter_eq_nil_iff]

theorem bounded {p i} (ok : sorted p) (sel : asked p i) : 1 ≤ i ∧ i ≤ 24 := by
  unfold asked at sel
  unfold sorted at ok
  omega

theorem answered {p w copy} (passed : check p w copy) :
    ∀ i, asked p i → w i = copy i := by
  intro i pos
  rcases pos with rfl | rfl | rfl
  · exact passed.1
  · exact passed.2.1
  · exact passed.2.2

theorem unasked {p} (ok : sorted p) : ∃ i, 1 ≤ i ∧ i ≤ 24 ∧ ¬ asked p i := by
  unfold sorted at ok
  by_cases a : p.a = 1
  · by_cases b : p.b = 2
    · by_cases c : p.c = 3
      · exact ⟨4, by unfold asked; omega⟩
      · exact ⟨3, by unfold asked; omega⟩
    · exact ⟨2, by unfold asked; omega⟩
  · exact ⟨1, by unfold asked; omega⟩

theorem limitOfCheck {p} (ok : sorted p) (w : Words) :
    ∃ copy, check p w copy ∧ ∃ i, 1 ≤ i ∧ i ≤ 24 ∧ w i ≠ copy i := by
  obtain ⟨i, lo, hi, other⟩ := unasked ok
  let copy := fun j => if i = j then w j + 1 else w j
  have a : i ≠ p.a := fun e => other (Or.inl e)
  have b : i ≠ p.b := fun e => other (Or.inr (Or.inl e))
  have c : i ≠ p.c := fun e => other (Or.inr (Or.inr e))
  exact ⟨copy, by simp [copy, check, a, b, c], i, lo, hi, by simp [copy]⟩

-- Browser revealArgs can allow an exact fee. Only the native high-level
-- plan above insists on a positive remaining amount after a claim.
def browser (v fee : Nat) : Option (Nat × Nat × Nat) :=
  if fee > v then none else some (0, 0, v - fee)

theorem browserNative {c q k saved t} (h : plan c q (.claim k saved) = some t) :
    browser c.value q.fee = some (t.recipient, t.out, t.change.value) := by
  obtain ⟨ok, _, _, rfl⟩ := claimPlan.mp h
  simp [browser, Nat.not_lt.mpr (Nat.le_of_lt ok.2)]

theorem feeBoundary (key n fee k limit : Nat) (saved : Option Nat) :
    browser fee fee = some (0, 0, 0) ∧
    plan ⟨key, n, fee⟩ ⟨fee, limit⟩ (.claim k saved) = none := by
  simp [browser, plan]

end Ghost.Claim

#print axioms Ghost.Claim.observed
#print axioms Ghost.Claim.passes
#print axioms Ghost.Claim.bounded
#print axioms Ghost.Claim.answered
#print axioms Ghost.Claim.unasked
#print axioms Ghost.Claim.limitOfCheck
#print axioms Ghost.Claim.browserNative
#print axioms Ghost.Claim.feeBoundary

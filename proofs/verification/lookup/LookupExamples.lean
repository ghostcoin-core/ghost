import LookupReplay

namespace Ghost.Lookup
open Opening

def walk (ix : Index) (t : Nat) : Option Nat → List Nat → Bool
  | none, [] => true
  | some p, p'::rest =>
    match ix (p+1) with
    | none => false
    | some c =>
      decide (p = p' ∧ c.key = key t p ∧ p < 2^40 - 1) && walk ix t (more t c) rest
  | _,_ => false

def check (ix : Index) (t i : Nat) (xs : List Nat) : Bool :=
  match ix i with
  | none => false
  | some c =>
    decide (0 < t ∧ t < 2^128 ∧ tag c.key < t ∧ (tag c.next = 0 ∨ t ≤ tag c.next)) &&
      walk ix t (more t c) xs

theorem walkOK {ix t start xs} (h : walk ix t start xs = true) : Read ix t start xs := by
  induction xs generalizing start with
  | nil => cases start <;> first | exact .stop | contradiction
  | cons p ps ih =>
    cases start with
    | none => contradiction
    | some q =>
      rw [walk] at h
      split at h
      · contradiction
      next c atQ =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨⟨rfl,eq,f⟩,tail⟩ := h
        exact .item (c := c) ⟨atQ,eq,f⟩ (ih tail)

theorem checkOK {ix t i xs} (h : check ix t i xs = true) : Completed ix t xs := by
  unfold check at h
  split at h
  · contradiction
  next c e =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨⟨h.1.1,h.1.2.1⟩,i,c,e,h.1.2.2,walkOK h.2⟩

def afterTwelve := Links.index (rows (snapshots[12]?.getD []))

theorem finalState : History afterTwelve :=
  observed _ (by decide)

theorem copies : check afterTwelve (idOf 5) 9 [0,2,6,9] = true := by decide

theorem positions : ∀ p, has afterTwelve (idOf 5) p ↔ p ∈ [0,2,6,9] :=
  fun p => (complete finalState (checkOK copies) p).symm

theorem missing : check afterTwelve (idOf 6) 10 [] = true := by decide

theorem high : check afterTwelve (idOf 255) 11 [3] = true := by decide

theorem bytesUsed : cost [0,2,6,9] = 6660 ∧ cost [] = 1332 := by decide

end Ghost.Lookup

#print axioms Ghost.Lookup.walkOK
#print axioms Ghost.Lookup.checkOK
#print axioms Ghost.Lookup.finalState
#print axioms Ghost.Lookup.copies
#print axioms Ghost.Lookup.positions
#print axioms Ghost.Lookup.missing
#print axioms Ghost.Lookup.high
#print axioms Ghost.Lookup.bytesUsed

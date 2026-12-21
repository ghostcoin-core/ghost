import LookupMember

namespace Ghost.Lookup
open Opening

-- One authenticated membership witness per returned position. A chain
-- cannot stop until the final witness says there is no further match.
inductive Read (ix : Index) (t : Nat) : Option Nat → List Nat → Prop where
  | stop : Read ix t none []
  | item {p c rest} (ok : follows ix t p c) (tail : Read ix t (more t c) rest) :
      Read ix t (some p) (p::rest)

def Completed (ix : Index) (t : Nat) (ps : List Nat) :=
  legalTag t ∧ ∃ i c, ix i = some c ∧ low t c ∧ Read ix t (more t c) ps

variable {ix : Index} {t p q : Nat} {ps qs : List Nat} {atPos : Option Nat}

theorem deterministic (a : Read ix t atPos ps) (b : Read ix t atPos qs) : ps = qs := by
  induction a generalizing qs with
  | stop => cases b; rfl
  | item h _ ih =>
    cases b with
    | item h' tail =>
      cases memberUnique h h'
      rw [ih tail]

theorem allLater (hist : History ix) (valid : legalTag t) (run : Read ix t (some p) ps) :
    q ∈ ps ↔ has ix t q ∧ p ≤ q := by
  induction ps generalizing p with
  | nil => cases run
  | cons r rest ih =>
    cases run with
    | @item p c _ ok tail =>
      rw [List.mem_cons]
      cases m : more t c with
      | none =>
        rw [m] at tail
        cases tail
        have bound := (last hist valid ok).mp m
        simp only [List.not_mem_nil,or_false]
        exact ⟨fun e => e.symm ▸ And.intro (member ok) (Nat.le_refl _),
          fun h => Nat.le_antisymm (bound _ h.1) h.2⟩
      | some k =>
        rw [m] at tail
        rw [ih tail]
        have small := (nextEntry hist valid ok m).2.1
        constructor
        · rintro (e | ⟨found,lt⟩)
          · subst q; exact ⟨member ok,Nat.le_refl _⟩
          · exact ⟨found,by omega⟩
        · rintro ⟨found,le⟩
          by_cases same : q = r
          · exact Or.inl same
          · exact Or.inr ⟨found,adjacent hist ok m found (by omega)⟩

theorem ordered (hist : History ix) (valid : legalTag t) (run : Read ix t atPos ps) :
    ps.Pairwise (· < ·) := by
  induction run with
  | stop => exact .nil
  | @item p c rest ok tail ih =>
    refine .cons ?_ ih
    intro q mem
    cases next : more t c with
    | none => rw [next] at tail; cases tail; contradiction
    | some k =>
      rw [next] at tail
      exact Nat.lt_of_lt_of_le (nextEntry hist valid ok next).2.1
        ((allLater hist valid tail).mp mem).2

theorem complete (hist : History ix) (ok : Completed ix t ps) :
    ∀ q, q ∈ ps ↔ has ix t q := by
  obtain ⟨valid,i,c,e,lo,run⟩ := ok
  intro q
  unfold more at run
  split at run
  next same =>
    have top := (firstExact hist e lo valid same).1
    rw [allLater hist valid run]
    exact ⟨And.left,fun h => ⟨h,top.2 _ h⟩⟩
  next diff =>
    cases run
    have missing := (absent hist e lo valid).mp diff
    exact ⟨fun m => (List.not_mem_nil m).elim,fun m => (missing ⟨q,m⟩).elim⟩

theorem exactlyOnce (hist : History ix) (ok : Completed ix t ps) :
    ps.Nodup ∧ ps.Pairwise (· < ·) ∧ ∀ q, q ∈ ps ↔ has ix t q := by
  have found := complete hist ok
  obtain ⟨valid,_,_,_,_,run⟩ := ok
  have sorted := ordered hist valid run
  exact ⟨sorted.imp (fun h => Nat.ne_of_lt h),sorted,found⟩

theorem consistent (hist : History ix) (a : Completed ix t ps) (b : Completed ix t qs) :
    ps = qs := by
  obtain ⟨va,_,ca,ea,la,ra⟩ := a
  obtain ⟨vb,_,cb,eb,lb,rb⟩ := b
  have eq : more t ca = more t cb := by
    unfold more
    split <;> split
    next x y =>
      have pa := (firstExact hist ea la va x).1
      have pb := (firstExact hist eb lb vb y).1
      rw [Nat.le_antisymm (pa.2 _ pb.1) (pb.2 _ pa.1)]
    next x y =>
      exact ((absent hist eb lb vb).mp y ⟨_,(firstExact hist ea la va x).1.1⟩).elim
    next x y =>
      exact ((absent hist ea la va).mp x ⟨_,(firstExact hist eb lb vb y).1.1⟩).elim
    · rfl
  rw [eq] at ra
  exact deterministic ra rb

end Ghost.Lookup

#print axioms Ghost.Lookup.deterministic
#print axioms Ghost.Lookup.allLater
#print axioms Ghost.Lookup.ordered
#print axioms Ghost.Lookup.complete
#print axioms Ghost.Lookup.exactlyOnce
#print axioms Ghost.Lookup.consistent

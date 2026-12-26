import ReadOrdering

namespace Ghost.ReceiptRead
open HeaderParse

-- The accepted prefix stops immediately before one of these three
-- outcomes. Refusal includes the last invocation in the visible trace.
inductive Ending (a : Bytes) (s : Bool) (f : Visit → Bool) (i : Nat) : Bytes → Trace → Prop where
  | complete : Ending a s f i [] ⟨.done,i,[]⟩
  | bad {tail} (more : tail ≠ []) (fails : takeLog tail = none) :
      Ending a s f i tail ⟨.malformed,i,[]⟩
  | declined {tail l rest} (next : Step tail l rest) (hit : l.address = a)
      (no : f ⟨i,s,l⟩ = false) : Ending a s f i tail ⟨.refused,i,[⟨i,s,l⟩]⟩

theorem firstStop (a s f raw i) {fuel : Nat} (budget : raw.length ≤ fuel) :
    ∃ rows tail last, Prefix raw rows tail ∧ Permits f (events a s i rows) ∧
      Ending a s f (i + rows.length) tail last := by
  induction fuel generalizing raw i with
  | zero =>
    have e : raw = [] := List.length_eq_zero_iff.mp (by omega)
    subst raw
    exact ⟨[],[],_,.empty _,by simp [events,Permits],.complete⟩
  | succ n ih =>
    by_cases zero : raw = []
    · subst raw
      exact ⟨[],[],_,.empty _,by simp [events,Permits],.complete⟩
    cases parse : takeLog raw with
    | none => exact ⟨[],raw,_,.empty _,by simp [events,Permits],.bad zero parse⟩
    | some pair =>
      obtain ⟨l,rest⟩ := pair
      have step := takeLogIff.mp parse
      have less := stepSmaller step
      by_cases rejected : l.address = a ∧ f ⟨i,s,l⟩ = false
      · exact ⟨[],raw,_,.empty _,by simp [events,Permits],.declined step rejected.1 rejected.2⟩
      obtain ⟨rows,tail,last,p,ok,e⟩ := ih rest (i+1) (by omega)
      refine ⟨l::rows,tail,last,.cons step p,?_,?_⟩
      · intro v m
        rw [events] at m
        split at m
        · rcases List.mem_cons.mp m with rfl | later
          · cases e : f ⟨i,s,l⟩ with
            | false => exact False.elim (rejected ⟨by assumption,e⟩)
            | true => rfl
          · exact ok v later
        · exact ok v m
      · rw [List.length_cons,show i + (rows.length+1) = i+1+rows.length by omega]
        exact e

theorem finish {raw rows tail a s f i fuel last} (p : Prefix raw rows tail)
    (budget : raw.length ≤ fuel) (ok : Permits f (events a s i rows))
    (endAt : Ending a s f (i+rows.length) tail last) :
    scan a s f fuel raw i = prepend (events a s i rows) last := by
  cases endAt with
  | complete => simpa [prepend] using scanLogsComplete p budget ok
  | bad more fails => simpa [prepend] using malformedAfter p budget ok more fails
  | declined next hit no => exact rejectedAfter p next budget ok hit no

def Explanation (a : Bytes) (f : Visit → Bool) (raw : Bytes) (t : Trace) :=
  ((¬ ∃ head, WellFormed raw head) ∧ t = ⟨.malformed,0,[]⟩) ∨
  ∃ h rows tail last, WellFormed raw h ∧ Prefix h.logs rows tail ∧
    Permits f (events a h.success 0 rows) ∧ Ending a h.success f rows.length tail last ∧
    t = prepend (events a h.success 0 rows) last

theorem traceIff {a f raw t} : readReceipt a f raw = t ↔ Explanation a f raw t := by
  constructor
  · rintro rfl
    cases e : readHead raw with
    | none =>
      left
      constructor
      · rintro ⟨h,good⟩
        rw [headIff.mpr good] at e
        contradiction
      · simp [readReceipt,e]
    | some h =>
      obtain ⟨rows,tail,last,p,ok,ending⟩ := firstStop a h.success f h.logs 0 (Nat.le_refl _)
      right
      refine ⟨h,rows,tail,last,headIff.mp e,p,ok,by simpa using ending,?_⟩
      simpa [readReceipt,e] using finish p (Nat.le_refl _) ok ending
  · rintro (⟨no,rfl⟩ | ⟨h,rows,tail,last,good,p,ok,endAt,rfl⟩)
    · cases e : readHead raw with
      | none => simp [readReceipt,e]
      | some h => exact False.elim (no ⟨h,headIff.mp e⟩)
    · simp only [readReceipt,headIff.mpr good]
      exact finish p (Nat.le_refl _) ok (by simpa using endAt)

-- On success the cursor is returned. On failure it is the number
-- of log entries completed before the observed stop.
theorem cursorBound (a f raw) : (readReceipt a f raw).cursor < 2^32 := by
  have explain : Explanation a f raw (readReceipt a f raw) := traceIff.mp rfl
  rcases explain with ⟨_,e⟩ | ⟨h,rows,tail,last,good,p,_,ending,e⟩
  · rw [e]; decide
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,body⟩ := good
    have bound := fieldLimit body
    have size := prefixSize p
    have lt : rows.length < 2^32 := by omega
    rw [e]
    cases ending <;> exact lt

#print axioms firstStop
#print axioms finish
#print axioms traceIff
#print axioms cursorBound

end Ghost.ReceiptRead

import Agreement

namespace Ghost.Quote

open Ghost.Bundle

def ready (refs : Nat → Nat) (h gas beta : Nat) :=
  2 ≤ remaining h ∧ beta ≤ pageFee (refs (start h)) gas / gas

instance (refs : Nat → Nat) (h gas beta : Nat) : Decidable (ready refs h gas beta) := by
  unfold ready
  infer_instance

variable {refs : Nat → Nat} {h k gas beta paid : Nat}

theorem windowEnds (h : Nat) : 1 ≤ remaining h ∧ remaining h ≤ 4 ∧
    (remaining h < 2 ↔ h%4 = 3) := by
  unfold remaining start
  omega

theorem safeNumbers (h : Nat) (fits : h+4 < 2^53) :
    start h + 4 < 2^53 ∧ previous h < 2^53 ∧ start h/4*4 = start h := by
  unfold start previous
  unfold start
  omega

theorem freshFee (ok : ready refs h gas beta) :
    accepted refs h gas (pageFee (refs (start h)) gas) beta := by
  exact ⟨ok.2,Or.inl rfl⟩

theorem nextSameWindow (ok : ready refs h gas beta) : start (h+1) = start h := by
  have h' := ok.1
  unfold remaining start at *
  omega

theorem beforeRollover (past : h ≤ k) (same : k < h + remaining h) :
    start k = start h := by
  unfold remaining start at *
  omega

theorem carryWindow (past : h + remaining h ≤ k) (limit : k < h + remaining h + 4) :
    start k / 4 ≠ 0 ∧ previous k = start h := by
  unfold previous remaining start at *
  omega

theorem reuse (paidFor : paid = pageFee (refs (start h)) gas)
    (later : h ≤ k) (soon : k < h + remaining h + 4) :
    accepted refs k gas paid beta ↔ beta ≤ paid/gas := by
  refine ⟨fun a => a.1,fun ok => ⟨ok,?_⟩⟩
  by_cases before : k < h + remaining h
  · left
    rwa [beforeRollover later before]
  · obtain ⟨last,eq⟩ := carryWindow (Nat.le_of_not_lt before) soon
    right
    exact ⟨last,by rwa [eq]⟩

theorem expired (old : pageFee (refs (start k)) gas ≠ paid)
    (prior : pageFee (refs (previous k)) gas ≠ paid) :
    ¬accepted refs k gas paid beta := by
  rintro ⟨_,same | earlier⟩
  · exact old same.symm
  · exact prior earlier.2.symm

theorem currentAtRollover (same : start h = h) (including : refs h = beta)
    (pos : 0 < gas) : ready refs h gas beta := by
  unfold ready remaining
  rw [same,including,computed,inclusionCover pos]
  have substantial : beta ≤ price beta := Nat.le_of_lt (priceUp beta)
  have enough := Nat.mul_le_mul_left gas substantial
  unfold charge basePart
  omega

end Ghost.Quote

#print axioms Ghost.Quote.windowEnds
#print axioms Ghost.Quote.safeNumbers
#print axioms Ghost.Quote.freshFee
#print axioms Ghost.Quote.nextSameWindow
#print axioms Ghost.Quote.beforeRollover
#print axioms Ghost.Quote.carryWindow
#print axioms Ghost.Quote.reuse
#print axioms Ghost.Quote.expired
#print axioms Ghost.Quote.currentAtRollover

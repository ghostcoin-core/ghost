import MixedOpening

namespace Ghost.DataFlow

open Ghost.Opening (Holder gasData gasCoin)

variable {g p q b h i fee : Nat} {refs : Nat → Nat}

-- The quote identifies the reference value for a fixed positive gas cost.
-- A tie between two heights has no effect on either side of the fee split.
theorem strictQuote (pos : 0 < g) (lt : p < q) :
    Quote.pageFee p g < Quote.pageFee q g := by
  have more : p + p/8 + p/20000 + 1 < q + q/8 + q/20000 + 1 := by omega
  have cost := Nat.mul_lt_mul_of_pos_left more pos
  simp only [Quote.pageFee]
  exact Nat.add_lt_add_of_lt_of_le cost (Nat.div_le_div_right (Nat.add_le_add_right (Nat.le_of_lt cost) _))

theorem referenceExact (pos : 0 < g)
    (same : Quote.pageFee p g = Quote.pageFee q g) : p = q := by
  rcases Nat.lt_trichotomy p q with h | h | h
  · exact False.elim ((Nat.ne_of_lt (strictQuote pos h)) same)
  · exact h
  · exact False.elim ((Nat.ne_of_lt (strictQuote pos h)) same.symm)

theorem priceRead (pos : 0 < g) (picked : Bundle.choose refs h g fee i)
    (quoted : fee = Quote.pageFee p g) :
    refs i = p ∧ i ≤ h ∧ h - i ≤ 7 ∧ i % 4 = 0 := by
  have cost := (Bundle.exactMatch picked).2
  rw [← Quote.computed] at cost
  exact ⟨referenceExact pos (cost.trans quoted),Bundle.noLongWalk picked⟩

theorem actualSplit (pos : 0 < g) (ok : Quote.nodeAccepts refs h g fee b)
    (quoted : fee = Quote.pageFee p g) :
    ∃ i, Bundle.choose refs h g fee i ∧ refs i = p ∧ i ≤ h ∧ h - i ≤ 7 ∧
      Bundle.burn (refs i) g b = g * max b (Opening.price p) ∧
      Bundle.tip (refs i) g b = fee - g * max b (Opening.price p) := by
  obtain ⟨n,pick,_⟩ := ok
  obtain ⟨ref,inRange,near,_⟩ := priceRead pos pick quoted
  refine ⟨n,pick,ref,inRange,near,?_,?_⟩
  · rw [ref]; rfl
  · rw [Bundle.tip,(Bundle.exactMatch pick).2,ref]; rfl

variable {xs : List Holder} {old s u : Ledger} {r : Block} {room : Nat}

theorem paidFile {c : Close} (valid : Valid s) (hdr : fits xs s r)
    (yes : one xs old s r room (.close c) = some u) :
    let atHeight := PrivateSettlement.current s.coin (row r room (.close c))
    ∃ i, Bundle.choose atHeight s.coin.bases.length gasData c.fee i ∧
      atHeight i = c.reference ∧ i ≤ s.coin.bases.length ∧ s.coin.bases.length - i ≤ 7 ∧
      Bundle.burn (atHeight i) gasData r.base = c.burn r.base ∧
      Bundle.tip (atHeight i) gasData r.base = c.tip r.base := by
  have ok := (taken yes).1.1.2
  exact actualSplit (by decide) (acceptedFile valid.bounds hdr ok) ok.2.2.2.1

theorem paidCoin {w : PrivateSettlement.Withdrawal} (valid : Valid s) (hdr : fits xs s r)
    (yes : one xs old s r room (.coin (.reveal w)) = some u) :
    let atHeight := PrivateSettlement.current s.coin (row r room (.coin (.reveal w)))
    ∃ i, Bundle.choose atHeight s.coin.bases.length gasCoin w.fee i ∧
      atHeight i = w.reference ∧ i ≤ s.coin.bases.length ∧ s.coin.bases.length - i ≤ 7 ∧
      Bundle.burn (atHeight i) gasCoin r.base = w.burn r.base ∧
      Bundle.tip (atHeight i) gasCoin r.base = w.tip r.base := by
  have ok := (taken yes).1.2
  exact actualSplit (by decide) (acceptedCoin valid.bounds hdr yes).1 ok.2.2.2.1

#print axioms strictQuote
#print axioms referenceExact
#print axioms priceRead
#print axioms actualSplit
#print axioms paidFile
#print axioms paidCoin

end Ghost.DataFlow

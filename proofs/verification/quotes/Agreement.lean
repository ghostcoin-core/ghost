import NextPrice

namespace Ghost.Quote

open Ghost.Bundle

def start (h : Nat) := h - h%4
def previous (h : Nat) := start h - 4
def remaining (h : Nat) := start h + 4 - h

def pageFee (ref gas : Nat) :=
  let base := gas * (ref + ref/8 + ref/20000 + 1)
  base + (base + 9)/10

def matchesPrice (refs : Nat → Nat) (h gas paid : Nat) :=
  paid = pageFee (refs (start h)) gas ∨
    (start h / 4 ≠ 0 ∧ paid = pageFee (refs (previous h)) gas)

def accepted (refs : Nat → Nat) (h gas paid beta : Nat) :=
  beta ≤ paid / gas ∧ matchesPrice refs h gas paid

instance (refs : Nat → Nat) (h gas paid beta : Nat) : Decidable (accepted refs h gas paid beta) := by
  unfold accepted matchesPrice
  infer_instance

def nodeAccepts (refs : Nat → Nat) (h gas paid beta : Nat) :=
  ∃ u, choose refs h gas paid u ∧ covered (refs u) gas beta

variable {refs : Nat → Nat} {h gas paid beta : Nat}

theorem first (h : Nat) : start h = windowStart h := by
  unfold start windowStart
  omega

theorem preceding (h : Nat) : previous h = windowStart (windowStart h-1) := by
  unfold previous start windowStart
  omega

theorem hasPrevious (h : Nat) : start h/4 ≠ 0 ↔ windowStart h ≠ 0 := by
  unfold start windowStart
  omega

theorem computed (ref gas : Nat) : pageFee ref gas = charge ref gas := by
  have tipBound := nominalExact (basePart ref gas)
  change basePart ref gas + (basePart ref gas + 9) / 10 = _
  unfold charge
  omega

theorem inclusionCover (pos : 0 < gas) : beta ≤ paid / gas ↔ gas*beta ≤ paid := by
  rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm]

theorem acceptedOfNode (pos : 0 < gas) (ok : nodeAccepts refs h gas paid beta) :
    accepted refs h gas paid beta := by
  obtain ⟨u,choice,paidFor⟩ := ok
  have priceEq := (exactMatch choice).2
  refine ⟨(inclusionCover pos).mpr ?_,?_⟩
  · rw [←priceEq]
    exact ((coverIff pos).mp paidFor).2
  · unfold matchesPrice
    rw [hasPrevious,first,preceding,computed,computed]
    unfold choose at choice
    dsimp only at choice
    split at choice
    · left; exact Eq.symm (by assumption)
    · exact Or.inr ⟨choice.2.1,choice.2.2.2.1.symm⟩

-- Previous and current can have identical prices. The node always uses
-- the current one first and refuses if the current computation overflowed.
theorem nodeOfAccepted (pos : 0 < gas)
    (currentFits : charge (refs (windowStart h)) gas < modulus)
    (paidFits : paid < modulus) (ok : accepted refs h gas paid beta) :
    nodeAccepts refs h gas paid beta := by
  obtain ⟨cover,matchPrice⟩ := ok
  have funds := (inclusionCover pos).mp cover
  have q := (validQuote pos).mpr currentFits
  unfold matchesPrice at matchPrice
  rw [hasPrevious,first,preceding,computed,computed] at matchPrice
  by_cases here : charge (refs (windowStart h)) gas = paid
  · refine ⟨windowStart h,?_,(coverIff pos).mpr ⟨currentFits,by rwa [here]⟩⟩
    simp [choose,here,q]
  · have old := matchPrice.resolve_left (Ne.symm here)
    have oldLimit : charge (refs (windowStart (windowStart h - 1))) gas < modulus := by
      rw [←old.2]; exact paidFits
    have oldQ := (validQuote pos).mpr oldLimit
    refine ⟨windowStart (windowStart h-1),?_,(coverIff pos).mpr ⟨oldLimit,by rwa [←old.2]⟩⟩
    exact ⟨q,by rw [if_neg here]; exact ⟨old.1,oldQ,old.2.symm,rfl⟩⟩

theorem agreement (pos : 0 < gas)
    (currentFits : charge (refs (windowStart h)) gas < modulus)
    (paidFits : paid < modulus) :
    accepted refs h gas paid beta ↔ nodeAccepts refs h gas paid beta :=
  ⟨nodeOfAccepted pos currentFits paidFits,acceptedOfNode pos⟩

theorem acceptedCover (pos : 0 < gas)
    (currentFits : charge (refs (windowStart h)) gas < modulus)
    (paidFits : paid < modulus) (ok : accepted refs h gas paid beta) :
    ∃ u, u ≤ h ∧ h-u ≤ 7 ∧ u % 4 = 0 ∧
      paid = burn (refs u) gas beta + tip (refs u) gas beta ∧
      gas*beta ≤ burn (refs u) gas beta := by
  obtain ⟨u,pick,valid⟩ := nodeOfAccepted pos currentFits paidFits ok
  obtain ⟨le,short,align⟩ := noLongWalk pick
  obtain ⟨splitFee,enough,_⟩ := matchedSplit pick valid
  exact ⟨u,le,short,align,splitFee,enough⟩

end Ghost.Quote

#print axioms Ghost.Quote.first
#print axioms Ghost.Quote.preceding
#print axioms Ghost.Quote.hasPrevious
#print axioms Ghost.Quote.computed
#print axioms Ghost.Quote.inclusionCover
#print axioms Ghost.Quote.acceptedOfNode
#print axioms Ghost.Quote.nodeOfAccepted
#print axioms Ghost.Quote.agreement
#print axioms Ghost.Quote.acceptedCover

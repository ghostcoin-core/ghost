import MatrixOrder

namespace Ghost.Expand
open Ghost.Hint

variable {r p : Table} {base : Int} {i j k : Nat}

theorem Matrix.inOrder (m : Matrix r p base) (le : i < j) (bound : j < 280)
    (first : (traffic r p i).2.2 = 1) (second : (traffic r p j).2.2 = 1) :
    (traffic r p i).1 < (traffic r p j).1 := by
  have earlier : i < 280 := by omega
  have a := (m.counts earlier).mp first
  have b := (m.counts bound).mp second
  rw [m.sent earlier a,m.sent bound b]
  have less := strict a.1 le
  dsimp
  omega

theorem Matrix.wireUnique (m : Matrix r p base) (a : i < 280) (b : j < 280)
    (first : (traffic r p i).2.2 = 1) (second : (traffic r p j).2.2 = 1)
    (same : (traffic r p i).1 = (traffic r p j).1) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · have := m.inOrder lt b first second; omega
  · exact eq
  · have := m.inOrder gt a second first; omega

theorem Matrix.everyWire (m : Matrix r p base) (pos : i < capacity) :
    ∃ j < 280, traffic r p j = (base+i,candidate r j,1) ∧
      candidate r j < cutoff ∧ (choices r j).length = i := by
  obtain ⟨j,lt,good,eq⟩ := locate (Nat.lt_of_lt_of_le pos m.enough)
  have on : chosen r j := ⟨good,by omega⟩
  refine ⟨j,lt,?_,good,(countLength r j).symm.trans eq⟩
  rw [m.sent lt on,eq]

theorem Matrix.onlyThese (m : Matrix r p base) (pos : i < 280)
    (yes : (traffic r p i).2.2 = 1) :
    base ≤ (traffic r p i).1 ∧ (traffic r p i).1 < base+256 ∧
    0 ≤ (traffic r p i).2.1 ∧ (traffic r p i).2.1 < cutoff := by
  have on := (m.counts pos).mp yes
  have size : i/8 < rowCount := by unfold rowCount; omega
  have bound : 0 ≤ candidate r i :=
    (candidateRange ((m.rows _ size).step (by omega : i%8 < 8))).1
  have low := on.1
  have rank := on.2
  unfold capacity at rank
  rw [m.sent pos on]
  dsimp
  omega

theorem Matrix.noTail (m : Matrix r p base) (pos : i < 280)
    (extra : capacity ≤ accepted r i) : (traffic r p i).2.2 = 0 :=
  m.notSent pos (fun h => (Nat.not_lt_of_ge extra) h.2)

theorem Matrix.noOversize (m : Matrix r p base) (pos : i < 280)
    (bad : cutoff ≤ candidate r i) : (traffic r p i).2.2 = 0 :=
  m.notSent pos (fun h => (Int.not_lt_of_ge bad) h.1)

theorem Matrix.skipBudget (m : Matrix r p base) : 280 - (choices r 280).length ≤ 24 := by
  have := m.enough
  unfold capacity at this
  rw [← countLength]
  omega

theorem incomplete (short : (choices r 280).length < 256) : ¬ Matrix r p base := by
  intro m
  have := m.enough
  unfold capacity at this
  rw [countLength] at this
  omega

end Ghost.Expand

#print axioms Ghost.Expand.Matrix.inOrder
#print axioms Ghost.Expand.Matrix.wireUnique
#print axioms Ghost.Expand.Matrix.everyWire
#print axioms Ghost.Expand.Matrix.onlyThese
#print axioms Ghost.Expand.Matrix.noTail
#print axioms Ghost.Expand.Matrix.noOversize
#print axioms Ghost.Expand.Matrix.skipBudget
#print axioms Ghost.Expand.incomplete

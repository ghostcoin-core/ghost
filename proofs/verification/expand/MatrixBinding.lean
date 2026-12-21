import MatrixInput

namespace Ghost.Expand
open Ghost.Hint

def sameLanes (r s : Table) :=
  ∀ i < rowCount, ∀ j < 3, ∀ k < 4, lanePart (r i) j k = lanePart (s i) j k

variable {r s p t : Table} {base : Int} {k : Nat}

theorem sequence (m : Matrix r p base) (n : Matrix s t base)
    (same : sameLanes r s) (size : k < 280) : candidate r k = candidate s k := by
  have row : k/8 < rowCount := by unfold rowCount; omega
  exact sameCandidates (m.rows _ row) (n.rows _ row) (same _ row) (k%8) (by omega)

theorem progressSame (m : Matrix r p base) (n : Matrix s t base)
    (same : sameLanes r s) (size : k ≤ 280) : accepted r k = accepted s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [accepted.eq_2,accepted.eq_2,ih (by omega),sequence m n same size]

theorem sameSelection (m : Matrix r p base) (n : Matrix s t base)
    (same : sameLanes r s) (size : k < 280) : chosen r k ↔ chosen s k := by
  unfold chosen
  rw [progressSame m n same (Nat.le_of_lt size),sequence m n same size]

theorem matchingTraffic (m : Matrix r p base) (n : Matrix s t base)
    (same : sameLanes r s) (size : k < 280) : traffic r p k = traffic s t k := by
  have wire : (traffic r p k).1 = (traffic s t k).1 := by
    change (p (k/8) 3 + index (r (k/8)) (k%8)) % (modulus : Int) =
      (t (k/8) 3 + index (s (k/8)) (k%8)) % (modulus : Int)
    have row : k/8 < rowCount := by unfold rowCount; omega
    rw [m.target _ row,n.target _ row,m.atIndex size,n.atIndex size]
    unfold position
    rw [progressSame m n same (Nat.le_of_lt size)]
  apply Prod.ext wire
  apply Prod.ext (sequence m n same size)
  have iff := sameSelection m n same size
  by_cases selected : chosen r k
  · rw [(m.counts size).mpr selected,(n.counts size).mpr (iff.mp selected)]
  · rw [m.notSent size selected,n.notSent size (mt iff.mpr selected)]

-- A conditional statement about exact message balance. Count each unit
-- send once, including any additional sends from outside these 35 rows.
abbrev Message := Int × Int

structure Balanced (sent : List Message) (wires : Int → Int) where
  limit : sent.length < modulus
  weight : Int → Nat
  counts : ∀ a x, sent.count (a,x) % modulus = if x = wires a then weight a % modulus else 0

theorem pointsTo {sent : List Message} {wires : Int → Int} {a x : Int}
    (ok : Balanced sent wires) (used : (a,x) ∈ sent) : wires a = x := by
  have pos := List.count_pos_iff.mpr used
  have cap := Nat.lt_of_le_of_lt (List.count_le_length (a := (a,x))) ok.limit
  have exactCount := ok.counts a x
  rw [Nat.mod_eq_of_lt cap] at exactCount
  split at exactCount
  · exact Eq.symm (by assumption)
  · omega

theorem actualOutputs (m : Matrix r p base) {sent : List Message} {wires : Int → Int}
    (ok : Balanced sent wires) (included : ∀ j < 280, (traffic r p j).2.2 = 1 →
      ((traffic r p j).1,(traffic r p j).2.1) ∈ sent) (rank : k < capacity) :
    ∃ j < 280, candidate r j < cutoff ∧ (choices r j).length = k ∧
      wires (base+k) = candidate r j := by
  obtain ⟨j,lt,active,good,earlier⟩ := m.everyWire rank
  have member := included j lt (by rw [active])
  rw [active] at member
  exact ⟨j,lt,good,earlier,pointsTo ok member⟩

end Ghost.Expand

#print axioms Ghost.Expand.sequence
#print axioms Ghost.Expand.progressSame
#print axioms Ghost.Expand.sameSelection
#print axioms Ghost.Expand.matchingTraffic
#print axioms Ghost.Expand.pointsTo
#print axioms Ghost.Expand.actualOutputs

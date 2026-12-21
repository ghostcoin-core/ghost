import ExpansionMatrix

namespace Ghost.Expand
open Ghost.Hint

def chosen (r : Table) (k : Nat) := candidate r k < cutoff ∧ accepted r k < capacity

def traffic (r p : Table) (k : Nat) :=
  candidateMessage (r (k/8)) (p (k/8)) (k%8)

def choices (r : Table) (k : Nat) :=
  (List.range k).filter (fun i => decide (candidate r i < cutoff))

theorem countLength (r : Table) (k : Nat) : accepted r k = (choices r k).length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [accepted,ih]
    unfold choices
    rw [List.range_succ,List.filter_append,List.length_append]
    by_cases test : candidate r k < cutoff <;> simp [test]

variable {r p : Table} {base : Int} {k i j : Nat}

theorem monotone (r : Table) (le : i ≤ j) : accepted r i ≤ accepted r j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq]; exact Nat.le_refl _
    have prev := ih (by omega)
    rw [accepted.eq_2]
    omega

theorem strict (good : candidate r i < cutoff) (lt : i < j) :
    accepted r i < accepted r j := by
  have later := monotone r (i := i+1) lt
  rw [accepted,if_pos good] at later
  omega

theorem locate (rank : i < accepted r k) :
    ∃ j < k, candidate r j < cutoff ∧ accepted r j = i := by
  induction k with
  | zero => rw [accepted] at rank; omega
  | succ k ih =>
    by_cases earlier : i < accepted r k
    · obtain ⟨j,lt,ok⟩ := ih earlier
      exact ⟨j,by omega,ok⟩
    rw [accepted] at rank
    split at rank
    · exact ⟨k,by omega,by assumption,by omega⟩
    · omega

theorem Matrix.atIndex (m : Matrix r p base) (size : k < 280) :
    index (r (k/8)) (k%8) = position r k := by
  rw [m.indexExact (by unfold rowCount; omega) (by omega),Nat.div_add_mod]

theorem Matrix.counts (m : Matrix r p base) (size : k < 280) :
    (traffic r p k).2.2 = 1 ↔ chosen r k := by
  have row : k/8 < rowCount := by unfold rowCount; omega
  have pos : k%8 < 8 := by omega
  have emits := selected ((m.rows _ row).step pos) (m.progress row (Nat.le_of_lt pos))
  change (atPos r k).act = 1 ↔ _
  unfold atPos
  rw [emits,m.atIndex size]
  change (if candidate r k < cutoff ∧ position r k < 256 then (1:Int) else 0) = 1 ↔ _
  simp [chosen,positionOpen]

theorem Matrix.notSent (m : Matrix r p base) (size : k < 280) (off : ¬ chosen r k) :
    (traffic r p k).2.2 = 0 := by
  have bit : isBit (traffic r p k).2.2 :=
    actionBit ((m.rows (k/8) (by unfold rowCount; omega)).step (by omega : k%8 < 8))
      (m.progress (by unfold rowCount; omega) (by omega)).binary
  exact bit.resolve_right (mt (m.counts size).mp off)

theorem Matrix.sent (m : Matrix r p base) (size : k < 280) (on : chosen r k) :
    traffic r p k = (base + accepted r k,candidate r k,1) := by
  have yes := (m.counts size).mpr on
  have small := on.2
  have range := m.room
  have normal : position r k = accepted r k := by
    unfold position
    omega
  unfold capacity at small
  have bounded : (base + accepted r k) % (modulus : Int) = base + accepted r k :=
    Int.emod_eq_of_lt (by omega) (by omega)
  change ((p (k/8) 3 + index (r (k/8)) (k%8)) % (modulus : Int),candidate r k,
    (traffic r p k).2.2) = _
  rw [m.target (i := k/8) (by unfold rowCount; omega),m.atIndex size,normal,bounded,yes]

end Ghost.Expand

#print axioms Ghost.Expand.countLength
#print axioms Ghost.Expand.monotone
#print axioms Ghost.Expand.strict
#print axioms Ghost.Expand.locate
#print axioms Ghost.Expand.Matrix.atIndex
#print axioms Ghost.Expand.Matrix.counts
#print axioms Ghost.Expand.Matrix.notSent
#print axioms Ghost.Expand.Matrix.sent

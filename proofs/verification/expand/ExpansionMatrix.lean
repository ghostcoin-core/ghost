import ExpansionRow

namespace Ghost.Expand
open Ghost.Hint

abbrev Table := Nat → Row

structure Matrix (r p : Table) (base : Int) : Prop where
  rows : ∀ i < rowCount, ValidRow (r i) (p i)
  first : p 0 4 = 1
  last : p 34 5 = 1
  enabled : ∀ i < rowCount, p i 6 = 1
  target : ∀ i < rowCount, p i 3 = base
  room : 0 ≤ base ∧ base+255 < modulus
  outgoing : ∀ i < 34, p i 10 = 1
  incoming : ∀ i < 34, p (i+1) 9 = 1
  connected : ∀ i < 34, afterMessage (r i) (p i) = beforeMessage (r (i+1)) (p (i+1))

def atPos (r : Table) (k : Nat) := readAt (r (k/8)) (k%8)
def candidate (r : Table) (k : Nat) := value (atPos r k)

def accepted (r : Table) : Nat → Nat
  | 0 => 0
  | k+1 => accepted r k + if candidate r k < cutoff then 1 else 0

def position (r : Table) (k : Nat) : Int := ↑(min capacity (accepted r k))

variable {r p : Table} {base : Int} {i j : Nat}

theorem parameters : rowCount * 8 = 280 ∧ capacity = 256 ∧ cutoff = 8380417 := by decide

theorem rowMajor (r : Table) (i : Nat) (small : j < 8) :
    candidate r (8*i+j) = value (readAt (r i) j) := by
  unfold candidate atPos
  rw [show (8*i+j)/8 = i by omega,show (8*i+j)%8 = j by omega]

theorem positionStep (r : Table) (k : Nat) :
    position r (k+1) = position r k +
      if candidate r k < cutoff ∧ position r k < 256 then 1 else 0 := by
  unfold position capacity
  rw [accepted]
  split <;> split <;> omega

theorem positionOpen (r : Table) (k : Nat) :
    position r k < 256 ↔ accepted r k < capacity := by
  unfold position capacity
  omega

theorem Matrix.startState (m : Matrix r p base) (size : i < rowCount) :
    State (index (r i) 0) (flag (r i) 0) := by
  induction i with
  | zero =>
    have pair := firstRow (m.rows _ size) m.first
    rw [pair.1,pair.2]
    exact start
  | succ i ih =>
    unfold rowCount at size
    have valid := m.rows i (by unfold rowCount; omega)
    have prev := ih (by unfold rowCount; omega)
    have same := m.connected i (by omega)
    simp only [afterMessage,beforeMessage,Prod.mk.injEq,rowCountExact valid prev] at same
    rw [← same.2.1,← same.2.2.1]
    exact alongRow valid prev (Nat.le_refl _)

theorem Matrix.progress (m : Matrix r p base) (size : i < rowCount) (within : j ≤ 8) :
    State (index (r i) j) (flag (r i) j) :=
  alongRow (m.rows _ size) (m.startState size) within

theorem Matrix.within (m : Matrix r p base) (size : i < rowCount)
    (startAt : index (r i) 0 = position r (8*i)) (small : j ≤ 8) :
    index (r i) j = position r (8*i+j) := by
  induction j with
  | zero => exact startAt
  | succ j ih =>
    have prev := ih (by omega)
    have emitted := selected ((m.rows _ size).step small) (m.progress size (by omega : j ≤ 8))
    rw [index.eq_2,emitted,prev,Nat.add_succ,positionStep,rowMajor r i small]

theorem Matrix.starts (m : Matrix r p base) (size : i < rowCount) :
    index (r i) 0 = position r (8*i) := by
  induction i with
  | zero => exact (firstRow (m.rows _ size) m.first).1
  | succ i ih =>
    unfold rowCount at size
    have small : i < rowCount := by unfold rowCount; omega
    have linked := m.connected i (by omega)
    simp only [afterMessage,beforeMessage,Prod.mk.injEq,
      rowCountExact (m.rows _ small) (m.startState small)] at linked
    rw [← linked.2.1,Nat.mul_succ]
    exact m.within small (ih small) (Nat.le_refl _)

theorem Matrix.indexExact (m : Matrix r p base) (size : i < rowCount) (small : j ≤ 8) :
    index (r i) j = position r (8*i+j) :=
  m.within size (m.starts size) small

theorem Matrix.enough (m : Matrix r p base) : capacity ≤ accepted r 280 := by
  have last := finishedRow (m.rows 34 (by decide)) (m.startState (by decide)) m.last
  rw [m.indexExact (by decide) (by decide)] at last
  change position r 280 = 256 at last
  unfold position capacity at *
  omega

end Ghost.Expand

#print axioms Ghost.Expand.parameters
#print axioms Ghost.Expand.rowMajor
#print axioms Ghost.Expand.positionStep
#print axioms Ghost.Expand.positionOpen
#print axioms Ghost.Expand.Matrix.startState
#print axioms Ghost.Expand.Matrix.progress
#print axioms Ghost.Expand.Matrix.within
#print axioms Ghost.Expand.Matrix.starts
#print axioms Ghost.Expand.Matrix.indexExact
#print axioms Ghost.Expand.Matrix.enough

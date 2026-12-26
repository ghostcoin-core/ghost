import CacheHistory

namespace Ghost.CacheCut

-- Unit of work: one execution of the changed-loop body. This is independent
-- of elapsed time, costs outside the loop and the chosen hash function.
def visits (c : Cache α) (low last : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => visits c low last k + (active c low last k).toNat

theorem atMostFull (c : Cache α) (low last d : Nat) : visits c low last d ≤ d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [visits]
    cases active c low last k <;> simp <;> omega

def Blank (d : Nat) (c : Cache α) := ∀ k, k < d → ∀ i, (c k).slot i = none

theorem staysBlank {d n : Nat} {c : Cache α} (v : Valid d n c) (b : Blank d c)
    {low last : Nat} (le : low ≤ last) : Blank d (cut d c low last) := by
  intro k bound i
  rw [cutExact v le]
  simp only [full,if_pos bound,sweep,sweepAt,b k bound i]
  simp

-- The input to row k is n at the leaf level, then floor division by two
-- per level. In a cold build, active levels correspond exactly to changes
-- in this input. The first unchanged width ends the loop.
def incoming (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => index n k

theorem nextLevel (n k : Nat) : index n k = parent (incoming n k) := by
  cases k <;> rfl

theorem coldActive {d n : Nat} {c : Cache α} (v : Valid d n c) (b : Blank d c)
    {low : Nat} (le : low ≤ n) (k : Nat) (bound : k < d) :
    active c low (n+1) k = true ↔ incoming n k ≠ incoming (n+1) k := by
  induction k with
  | zero => simp [active,incoming]
  | succ k ih =>
    have hk : k < d := by omega
    have halted : (stepAt c low (n+1) k).2 = true ↔ index n k = index (n+1) k := by
      rw [stepAt,stopIff _ (indexMono (show low ≤ n+1 by omega) k)]
      simp [v.width _ hk,b k hk]
    rw [active,Bool.and_eq_true,ih hk,incoming,incoming]
    have next : incoming n k = incoming (n+1) k → index n k = index (n+1) k := by
      intro eq
      rw [nextLevel,eq,← nextLevel]
    cases h : (stepAt c low (n+1) k).2 <;> simp_all

def budget (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => budget n k + incoming n k

theorem coldDelta {d n : Nat} {c : Cache α} (v : Valid d n c) (b : Blank d c)
    {low : Nat} (le : low ≤ n) (rows : Nat) (bound : rows ≤ d) :
    visits c low (n+1) rows + budget n rows = budget (n+1) rows := by
  induction rows with
  | zero => rfl
  | succ k ih =>
    have prior := ih (by omega)
    have activeAt := coldActive v b le k (by omega)
    have size : incoming n k ≤ incoming (n+1) k ∧ incoming (n+1) k ≤ incoming n k + 1 := by
      cases k with
      | zero => simp [incoming]
      | succ j => exact ⟨indexMono (by omega) j,indexGrow (by omega) j⟩
    rw [visits,budget,budget]
    cases h : active c low (n+1) k <;> simp [h] at activeAt <;> simp <;> omega

def coldBuild (d : Nat) (low : Nat → Nat) : Nat → Cache α
  | 0 => cold α
  | n+1 => cut d (coldBuild d low n) (low n) (n+1)

def total (α : Type) (d : Nat) (low : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total α d low n + visits (coldBuild (α := α) d low n) (low n) (n+1) d

theorem coldState (d : Nat) {low : Nat → Nat} (h : ∀ n, low n ≤ n) (n : Nat) :
    Reachable d n (coldBuild (α := α) d low n) ∧ Blank d (coldBuild (α := α) d low n) := by
  induction n with
  | zero => exact ⟨.sentinel,fun _ _ _ => rfl⟩
  | succ k ih =>
    rw [coldBuild]
    exact ⟨.append ih.1 _ (h k),staysBlank (invariant ih.1) ih.2 (Nat.le.step (h k))⟩

theorem totalVisits (α : Type) (d : Nat) {low : Nat → Nat} (h : ∀ n, low n ≤ n) (n : Nat) :
    total α d low n = budget n d := by
  induction n with
  | zero =>
    rw [total]
    induction d with
    | zero => rfl
    | succ k ih =>
      rw [budget,← ih]
      cases k <;> simp [incoming,indexZero]
  | succ n ih =>
    obtain ⟨r,b⟩ := coldState (α := α) d h n
    rw [total,ih,Nat.add_comm]
    exact coldDelta (invariant r) b (h n) d (Nat.le_refl _)

theorem incomingShift (n k : Nat) : incoming n (k+1) = incoming (parent n) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change index n (k+1) = index (parent n) k
    rw [nextLevel n,nextLevel (parent n),ih]

theorem budgetStep (n d : Nat) : budget n (d+1) = n + budget (parent n) d := by
  induction d with
  | zero => simp [budget,incoming]
  | succ k ih => rw [budget,ih,budget,incomingShift,Nat.add_assoc]

theorem coldBound (α : Type) (d : Nat) {low : Nat → Nat} (h : ∀ n, low n ≤ n) (n : Nat) :
    total α d low n ≤ 2*n := by
  rw [totalVisits _ _ h]
  induction d generalizing n with
  | zero => simp [budget]
  | succ d ih =>
    rw [budgetStep]
    have half := ih (parent n)
    simp only [parentStep] at *
    omega

theorem twoColdIndexes (α β : Type) {left right : Nat → Nat}
    (a : ∀ n, left n ≤ n) (b : ∀ n, right n ≤ n) :
    total α depth left 8192 + total β depth right 8192 = 32766 ∧ 2 * depth * 8192 = 655360 := by
  rw [totalVisits _ _ a,totalVisits _ _ b]
  decide

#print axioms atMostFull
#print axioms staysBlank
#print axioms nextLevel
#print axioms coldActive
#print axioms coldDelta
#print axioms coldState
#print axioms totalVisits
#print axioms incomingShift
#print axioms budgetStep
#print axioms coldBound
#print axioms twoColdIndexes

end Ghost.CacheCut

import ExtractedCache

namespace Ghost.CacheCut

-- Rows are numbered from the leaves. Row 0 stores parents of leaves.
def index (n : Nat) : Nat → Nat
  | 0 => parent n
  | k + 1 => parent (index n k)

theorem parentStep (x : Nat) : parent x = x / 2 := by rfl

theorem indexMono {x y : Nat} (h : x ≤ y) (k : Nat) : index x k ≤ index y k := by
  induction k with
  | zero => simp only [index,parentStep]; omega
  | succ k ih => simp only [index,parentStep]; omega

theorem indexGrow {x y : Nat} (h : x ≤ y + 1) (k : Nat) :
    index x k ≤ index y k + 1 := by
  induction k with
  | zero => simp only [index,parentStep]; omega
  | succ k ih => simp only [index,parentStep]; omega

theorem indexZero (k : Nat) : index 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [index,ih]; rfl

-- Only in-bounds children imply anything about the parent. An absent row
-- position outside the current width denotes a fixed empty subtree.
structure Valid (depth last : Nat) (c : Cache α) : Prop where
  width : ∀ k, k < depth → (c k).length = index last k + 1
  outside : ∀ k, k < depth → (c k).truncated
  support : ∀ k i, k + 1 < depth → i ≤ index last k →
    (c k).slot i = none → (c (k + 1)).slot (parent i) = none

def cold (α : Type) : Cache α := fun _ => ⟨1,fun _ => none⟩

theorem newValid (d : Nat) : Valid d 0 (cold α) :=
  ⟨fun k _ => by simp [cold,indexZero],fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

def sweep (c : Cache α) (low last : Nat) : Cache α :=
  fun k => sweepRow (c k) (index low k) (index last k)

theorem sweepWidth (c : Cache α) (low last k : Nat) :
    (sweep c low last k).length = index last k + 1 := by rfl

theorem sweepOutside (c : Cache α) (low last k : Nat) :
    (sweep c low last k).truncated := by
  intro i out
  rw [sweepWidth] at out
  rw [sweep,sweepAt,if_neg (by omega)]

-- The initial allocation for the borrowed data marker list can jump
-- directly from one sentinel to any number of leaves.
theorem coldBulk (α : Type) (d last : Nat) :
    Valid d last (sweep (cold α) 0 last) := by
  refine ⟨fun k _ => sweepWidth _ _ _ _, fun k _ => sweepOutside _ _ _ _, ?_⟩
  intro k i h bound empty
  simp [sweep,sweepAt,cold]

-- For ordinary inserts the right boundary grows by at most one. This
-- covers arbitrary shortening as well as no change in the row length.
theorem sweepValid {c : Cache α} {d old last : Nat} (v : Valid d old c)
    (grow : last ≤ old + 1) (low : Nat) : Valid d last (sweep c low last) := by
  refine ⟨fun k _ => sweepWidth _ _ _ _, fun k _ => sweepOutside _ _ _ _, ?_⟩
  intro k i above bound empty
  have hk : k < d := by omega
  have step := indexGrow grow k
  rw [sweep,sweepAt,index,index]
  split
  · rename_i guard
    have before : i < index last k ∧ i < (c k).length ∧ i ≠ index low k := by
      rw [v.width k hk]
      simp only [parentStep] at guard
      omega
    rw [sweep,sweepAt,if_pos before] at empty
    apply v.support k i above _ empty
    have := before.2.1
    rw [v.width k hk] at this
    omega
  · rfl

#print axioms parentStep
#print axioms indexMono
#print axioms indexGrow
#print axioms indexZero
#print axioms newValid
#print axioms sweepWidth
#print axioms sweepOutside
#print axioms coldBulk
#print axioms sweepValid

end Ghost.CacheCut

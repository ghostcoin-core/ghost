import CommitHistory

namespace Ghost.RootBatch

def pack (base : Nat) (ds : List Nat) := ds.foldl (fun v d => v*base+d) 0
def Small (base : Nat) (ds : List Nat) := ∀ x ∈ ds, x < base

theorem packedLast (b : Nat) (xs : List Nat) (x : Nat) :
    pack b (xs ++ [x]) = pack b xs * b + x := by simp [pack,List.foldl_append]

theorem unpackLast {b u v x y : Nat} (hx : x < b) (hy : y < b)
    (h : u*b + x = v*b + y) : u = v ∧ x = y := by
  have small (x y i j : Nat) (bound : x < b) (lt : i < j) : i*b+x < j*b+y := by
    have le : (i+1)*b ≤ j*b := Nat.mul_le_mul_right b lt
    rw [Nat.add_mul,Nat.one_mul] at le
    omega
  rcases Nat.lt_trichotomy u v with lt|eq|gt
  · exact False.elim (Nat.ne_of_lt (small x y u v hx lt) h)
  · subst v
    exact ⟨rfl,Nat.add_left_cancel h⟩
  · exact False.elim (Nat.ne_of_lt (small y x v u hy gt) h.symm)

theorem reversed {b : Nat} {xs ys : List Nat}
    (hx : Small b xs) (hy : Small b ys) (length : xs.length = ys.length)
    (same : pack b xs.reverse = pack b ys.reverse) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.eq_nil_of_length_eq_zero length.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at length
    | cons y ys =>
      rw [List.reverse_cons,List.reverse_cons,packedLast,packedLast] at same
      have eq := unpackLast (hx x (by simp)) (hy y (by simp)) same
      have front := ih (ys := ys) (fun d mem => hx d (by simp [mem]))
        (fun d mem => hy d (by simp [mem])) (by simpa using length) eq.1
      rw [front,eq.2]

theorem injective {b : Nat} {xs ys : List Nat}
    (hx : Small b xs) (hy : Small b ys) (length : xs.length = ys.length)
    (same : pack b xs = pack b ys) : xs = ys := by
  have h : xs.reverse = ys.reverse := reversed
    (fun d mem => hx d (by simpa using mem)) (fun d mem => hy d (by simpa using mem))
    (by simpa using length) (by simpa using same)
  simpa using congrArg List.reverse h

def digit : Option Nat → Nat
  | none => 0
  | some h => h+1

theorem digitEqual {a b : Option Nat} : digit a = digit b ↔ a = b := by
  cases a <;> cases b <;> simp [digit]

theorem digitsSmall {xs : List Bool} (h : xs.length ≤ 4) :
    digit (Root.first 0 xs) < 8 := by
  cases found : Root.first 0 xs with
  | none => decide
  | some i =>
    have := (Root.locate found).2.1
    simp [digit]
    omega

end Ghost.RootBatch

#print axioms Ghost.RootBatch.packedLast
#print axioms Ghost.RootBatch.unpackLast
#print axioms Ghost.RootBatch.reversed
#print axioms Ghost.RootBatch.injective
#print axioms Ghost.RootBatch.digitEqual
#print axioms Ghost.RootBatch.digitsSmall

import RangeExistence

namespace Ghost.Range

def Decreasing (hs : List Nat) := hs.Pairwise (fun a b => b < a)

theorem below {hs : List Nat} {n : Nat} (order : Decreasing hs)
    (small : ∀ h ∈ hs, h < n) : size hs < 2^n := by
  induction hs generalizing n with
  | nil => exact Nat.two_pow_pos n
  | cons x xs ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp order
    have p := ih tail lt
    have top := small x (by simp)
    have b : 2^(x+1) ≤ 2^n := Nat.pow_le_pow_right (by decide) top
    rw [Nat.two_pow_succ] at b
    rw [size]
    omega

theorem uniqueHeights {hs ks : List Nat} (left : Decreasing hs) (right : Decreasing ks)
    (same : size hs = size ks) : hs = ks := by
  induction hs generalizing ks with
  | nil =>
    cases ks with
    | nil => rfl
    | cons y ys =>
      rw [size,size] at same
      have := Nat.two_pow_pos y
      omega
  | cons x xs ih =>
    cases ks with
    | nil =>
      rw [size,size] at same
      have := Nat.two_pow_pos x
      omega
    | cons y ys =>
      obtain ⟨lt,a⟩ := List.pairwise_cons.mp left
      obtain ⟨gt,b⟩ := List.pairwise_cons.mp right
      have ax := below a lt
      have by' := below b gt
      rw [size,size] at same
      have xy : x = y := by
        rcases Nat.lt_trichotomy x y with lo|e|hi
        · have p : 2^(x+1) ≤ 2^y := Nat.pow_le_pow_right (by decide) lo
          rw [Nat.two_pow_succ] at p
          omega
        · exact e
        · have p : 2^(y+1) ≤ 2^x := Nat.pow_le_pow_right (by decide) hi
          rw [Nat.two_pow_succ] at p
          omega
      subst y
      rw [ih a b (Nat.add_left_cancel same)]

theorem canonical {K : Hash} {hs : List Nat} {xs roots : List Node}
    (layout : Forest K hs xs roots) (order : Decreasing hs)
    (fits : xs.length < 2^64) : hs = peaks xs.length := by
  exact uniqueHeights order (descending _ _) ((forestLayout layout).1.symm.trans (totalLeaves fits).symm)

end Ghost.Range

#print axioms Ghost.Range.below
#print axioms Ghost.Range.uniqueHeights
#print axioms Ghost.Range.canonical

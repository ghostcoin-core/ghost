import FrontAnchor

namespace Ghost.Opening.Frontier

-- A prefix ending at the same verified branch position can be reused
-- without changing the computed frontier. A different prefix is not assumed.
theorem resumeReplay (K tag h f n) (xs ys : List Digest) :
    replay K tag h f n (xs ++ ys) =
      replay K tag h (replay K tag h f n xs) (n + xs.length) ys := by
  induction xs generalizing f n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, replay, replay, ih, List.length_cons,
        show n + 1 + xs.length = n + (xs.length + 1) by omega]

-- One unit of potential for each occupied subtree. The extra bit
-- represents the final root when the tree is full.
def potential : Nat → Nat → Nat
  | 0, n => n
  | h+1, n => n % 2 + potential h (n/2)

theorem potentialBound {n h} (room : n < 2^h) : potential h n ≤ h := by
  induction h generalizing n with
  | zero => simp [potential]; omega
  | succ h ih =>
    rw [Nat.pow_succ] at room
    have := ih (n := n/2) (by omega)
    rw [potential]
    omega

theorem paidCarry {n h} (room : n < 2^h) :
    carries h n + potential h (n+1) = 1 + potential h n := by
  induction h generalizing n with
  | zero => simp [carries, potential, Nat.add_comm]
  | succ h ih =>
    rw [Nat.pow_succ] at room
    simp only [carries, potential]
    split
    · rw [show (n+1)/2 = n/2 by omega]
      omega
    · have := ih (n := n/2) (by omega)
      rw [show (n+1)/2 = n/2 + 1 by omega]
      omega

-- Count only calls to node inside the append loops. Root readback,
-- loading a record, checking a page and consensus validation are separate.
def carryWork (h n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => carries h n + carryWork h (n+1) k

theorem exactWork {h n k} (fits : n + k ≤ 2^h) :
    carryWork h n k + potential h (n+k) = k + potential h n := by
  induction k generalizing n with
  | zero => simp [carryWork]
  | succ k ih =>
    have head := paidCarry (h := h) (n := n) (by omega)
    have tail := ih (n := n+1) (by omega)
    rw [carryWork, show n+(k+1) = n+1+k by omega]
    omega

theorem boundedWork {h n k} (fits : n + k ≤ 2^h) : carryWork h n k ≤ k + h := by
  by_cases empty : k = 0
  · simp [empty, carryWork]
  have := potentialBound (n := n) (h := h) (by omega)
  have := exactWork fits
  omega

theorem releaseWork {n k} (fits : n + 1 + k ≤ capacity) :
    carries nodeDepth n + carryWork nodeDepth (n+1) k ≤ k + 33 := by
  have := boundedWork (h := nodeDepth) (n := n) (k := k+1) (by unfold capacity at fits; omega)
  rw [carryWork] at this
  unfold nodeDepth at *
  omega

end Ghost.Opening.Frontier

#print axioms Ghost.Opening.Frontier.resumeReplay
#print axioms Ghost.Opening.Frontier.potentialBound
#print axioms Ghost.Opening.Frontier.paidCarry
#print axioms Ghost.Opening.Frontier.exactWork
#print axioms Ghost.Opening.Frontier.boundedWork
#print axioms Ghost.Opening.Frontier.releaseWork

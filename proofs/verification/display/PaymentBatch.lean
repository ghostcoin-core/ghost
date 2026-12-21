import Std

namespace Ghost.Display

/-- Consecutive request IDs, after checking the JSON-RPC shape and integer types. -/
def fitsBatch (first count : Nat) (ids : List Nat) : Bool :=
  ids.length == count && decide ids.Nodup &&
    ids.all fun i => decide (first ≤ i ∧ i < first + count)

private theorem exactList {xs ys : List Nat} (distinct : xs.Nodup)
    (cover : xs ⊆ ys) (size : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have h : ys = [] := List.length_eq_zero_iff.mp size.symm
    subst ys
    exact .nil
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := List.nodup_cons.mp distinct
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (cover (by simp : x ∈ x :: xs))
    have h : xs ⊆ a ++ b := by
      intro y hy
      have mem := cover (by simp [hy] : y ∈ x :: xs)
      have ne : y ≠ x := by intro e; subst y; exact hx hy
      simpa [ne] using mem
    have len : xs.length = (a ++ b).length := by
      simp only [List.length_cons, List.length_append] at size ⊢
      omega
    exact (List.Perm.cons x (ih rest h len)).trans List.perm_middle.symm

/-- One result per ID follows from the actual length, bounds and duplicate checks,
    even if responses arrive out of order. -/
theorem exactReplyIds {first count : Nat} {ids : List Nat} (ok : fitsBatch first count ids) :
    ids.Perm (List.range' first count) := by
  simp only [fitsBatch, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at ok
  apply exactList ok.1.2 _ (by simp [ok.1.1])
  intro i hi
  have bound := ok.2 i hi
  exact List.mem_range'.mpr ⟨i - first, by omega, by simp; omega⟩

/-- Billing by request ID consumes exactly the same bytes in request order. -/
theorem orderedCost {first count : Nat} {ids : List Nat} (width : Nat → Nat)
    (ok : fitsBatch first count ids) :
    (ids.map width).sum = ((List.range' first count).map width).sum :=
  ((exactReplyIds ok).map width).sum_nat

/-- Each length is a decoded transaction. Include saved local bytes once. -/
def payBytes (remaining : Nat) : List Nat → Option Nat
  | [] => some remaining
  | x :: xs =>
    if x = 0 ∨ remaining < x then none else payBytes (remaining - x) xs

theorem evidenceBudget {sizes : List Nat} {cap left : Nat} :
    payBytes cap sizes = some left ↔ 0 ∉ sizes ∧ sizes.sum + left = cap := by
  induction sizes generalizing cap with
  | nil => simp [payBytes, eq_comm]
  | cons x xs ih =>
    rw [payBytes]
    split
    · rename_i short
      rcases short with zero | low
      · simp [zero]
      · simp [List.sum_cons]
        omega
    · rename_i enough
      have good : x ≠ 0 := fun h => enough (Or.inl h)
      have fits : x ≤ cap := Nat.le_of_not_gt (fun h => enough (Or.inr h))
      rw [ih]
      simp [Ne.symm good]
      omega

/-- A later group or the remaining single reads after a size refusal
    must continue with the unused bytes from the preceding group. -/
theorem continueReading (cap : Nat) (front back : List Nat) :
    payBytes cap (front ++ back) = (payBytes cap front).bind (fun left => payBytes left back) := by
  induction front generalizing cap with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, payBytes]
    split
    · rfl
    · exact ih _

end Ghost.Display

#print axioms Ghost.Display.exactReplyIds
#print axioms Ghost.Display.orderedCost
#print axioms Ghost.Display.evidenceBudget
#print axioms Ghost.Display.continueReading

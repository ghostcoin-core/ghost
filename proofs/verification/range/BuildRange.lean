import StackCarry

namespace Ghost.Range

def appendLeaves (K : Hash) : Stack → List Node → Stack
  | s,[] => s
  | s,x::xs => appendLeaves K (carry K s 0 x) xs

def checkedLeaves (K : Hash) : Stack → List Node → Option Stack
  | s,[] => some s
  | s,x::xs => (checkedCarry K s 0 x).bind fun t => checkedLeaves K t xs

def build (K : Hash) (xs : List Node) := appendLeaves K [] xs

variable {K : Hash} {s : Stack} {xs : List Node}

theorem appended (base : Stacked K xs s) (next : List Node) :
    Stacked K (xs++next) (appendLeaves K s next) := by
  induction next generalizing s xs with
  | nil => simpa [appendLeaves]
  | cons y ys ih =>
    have stacked := addTree base (.one y) (fun _ _ => Nat.zero_le _)
    simpa [appendLeaves] using ih stacked

theorem addSafe (base : Stacked K xs s) (next : List Node)
    (fit : weight (xs++next) < capacity) :
    checkedLeaves K s next = some (appendLeaves K s next) := by
  induction next generalizing s xs with
  | nil => rfl
  | cons y ys ih =>
    have small : weight (xs++[y]) < capacity := by
      rw [weightAppend,weightCons] at fit
      rw [weightAppend,weightCons]
      have : weight [] = 0 := rfl
      omega
    rw [checkedLeaves,carryOK base (.one y) small,Option.bind_some,appendLeaves]
    exact ih (addTree base (.one y) (fun _ _ => Nat.zero_le _)) (by simpa using fit)

theorem addSuccess (K : Hash) (next : List Node) {s t : Stack}
    (hit : checkedLeaves K s next = some t) : t = appendLeaves K s next := by
  induction next generalizing s with
  | nil => exact (Option.some.inj hit).symm
  | cons y ys ih =>
    rw [checkedLeaves] at hit
    cases v : checkedCarry K s 0 y with
    | none => simp [v] at hit
    | some u =>
      rw [v,Option.bind_some] at hit
      rw [appendLeaves,← carrySuccess _ _ _ _ v]
      exact ih hit

theorem built (K : Hash) {xs : List Node} (fits : xs.length < 2^64) :
    Forest K (peaks xs.length) xs (tips (build K xs)) ∧ (build K xs).length ≤ 64 := by
  apply peakStack _ fits
  exact appended .empty xs

theorem restart (K : Hash) (xs ys : List Node) (fit : weight (xs++ys) < capacity) :
    checkedLeaves K (build K xs) ys = some (build K (xs++ys)) := by
  have left : Stacked K xs (build K xs) := appended .empty xs
  rw [addSafe left ys fit]
  clear fit left
  unfold build
  generalize ([] : Stack) = s
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,appendLeaves,appendLeaves]
    exact ih _

end Ghost.Range

#print axioms Ghost.Range.appended
#print axioms Ghost.Range.addSafe
#print axioms Ghost.Range.addSuccess
#print axioms Ghost.Range.built
#print axioms Ghost.Range.restart

import PeakPath

namespace Ghost.Range

def checkedClimb (K : Hash) : Nat → Node → Nat → List Node → Option (Node × Nat)
  | _,x,seen,[] => if x.work < capacity then some (x,seen) else none
  | i,x,seen,y::ys =>
    let add := if i%2 = 0 then 0 else y.work
    if seen+add < capacity ∧ x.work+y.work < capacity then
      checkedClimb K (i/2) (step K i x y) (seen+add) ys
    else none

theorem exactClimb (K : Hash) (i : Nat) (x : Node) (seen : Nat) (xs : List Node)
    (small : seen ≤ x.work) : checkedClimb K i x seen xs =
    if x.work + weight xs < capacity then some (climb K i x xs,seen + toLeft i xs) else none := by
  induction xs generalizing i x seen with
  | nil => simp [checkedClimb,weight,climb,toLeft]
  | cons y ys ih =>
    simp only [checkedClimb,weightCons,climb,toLeft]
    have h : (if i%2 = 0 then 0 else y.work) ≤ y.work := by split <;> omega
    generalize (if i%2 = 0 then 0 else y.work) = delta at h ⊢
    split
    · rw [ih _ _ _ (by rw [stepWork]; omega),stepWork,Nat.add_assoc,Nat.add_assoc]
    · rw [if_neg (by omega : ¬x.work+(y.work+weight ys) < capacity)]

def checkedSum : Nat → List Node → Option Nat
  | seen,[] => if seen < capacity then some seen else none
  | seen,x::xs => if seen+x.work < capacity then checkedSum (seen+x.work) xs else none

theorem sumExact (seen : Nat) (xs : List Node) : checkedSum seen xs =
    if seen + weight xs < capacity then some (seen + weight xs) else none := by
  induction xs generalizing seen with
  | nil => simp [weight,checkedSum]
  | cons x xs ih =>
    rw [checkedSum,weightCons,ih,Nat.add_assoc]
    by_cases ok : seen+x.work < capacity
    · rw [if_pos ok]
    · rw [if_neg ok,if_neg (by omega : ¬seen + (x.work+weight xs) < capacity)]

theorem innerFits {x : Node} {xs ys : List Node}
    (ok : weight (xs ++ x::ys) < capacity) :
    x.fits ∧ weight xs + x.work ≤ weight (xs ++ x::ys) := by
  rw [weightAppend,weightCons] at *
  unfold Node.fits
  omega

end Ghost.Range

#print axioms Ghost.Range.exactClimb
#print axioms Ghost.Range.sumExact
#print axioms Ghost.Range.innerFits

import BagPeaks

namespace Ghost.Range

def step (K : Hash) (i : Nat) (x y : Node) :=
  if i%2 = 0 then merge K x y else merge K y x

def stepInput (i : Nat) (x y : Node) :=
  if i%2 = 0 then nodeInput x y else nodeInput y x

def climb (K : Hash) : Nat → Node → List Node → Node
  | _,x,[] => x
  | i,x,y::ys => climb K (i/2) (step K i x y) ys

def frames (K : Hash) : Nat → Node → List Node → List Bytes
  | _,_,[] => []
  | i,x,y::ys => stepInput i x y :: frames K (i/2) (step K i x y) ys

def toLeft : Nat → List Node → Nat
  | _,[] => 0
  | i,y::ys => (if i%2 = 0 then 0 else y.work) + toLeft (i/2) ys

theorem level (offset k : Nat) :
    (offset/2) >>> k = offset >>> (k+1) := by
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm 2]

theorem direction (offset k : Nat) :
    ((offset >>> k) &&& 1) = (offset / 2^k)%2 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 1

theorem stepWork (K : Hash) (i : Nat) (x y : Node) :
    (step K i x y).work = x.work+y.work := by
  unfold step
  split
  · rfl
  · exact Nat.add_comm _ _

theorem climbWork (K : Hash) (i : Nat) (x : Node) (path : List Node) :
    (climb K i x path).work = x.work + weight path := by
  induction path generalizing i x with
  | nil => simp [climb,weight]
  | cons y ys ih => rw [climb,ih,stepWork,weightCons,Nat.add_assoc]

theorem leftBound (i : Nat) (xs : List Node) : toLeft i xs ≤ weight xs := by
  induction xs generalizing i with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [toLeft,weightCons]
    exact Nat.add_le_add (by split <;> omega) (ih _)

theorem stepBind {K : Hash} {i : Nat} {x y u v : Node}
    (ok : (step K i x y).fits) (valid : (step K i u v).fits)
    (bind : K (stepInput i x y) = K (stepInput i u v) → stepInput i x y = stepInput i u v)
    (eq : step K i x y = step K i u v) : x = u ∧ y = v := by
  unfold stepInput at bind
  unfold step at ok valid eq
  split at eq
  · rename_i left
    simp only [if_pos left] at ok valid bind
    exact recoverPair ok valid bind eq
  · rename_i right
    simp only [if_neg right] at ok valid bind
    exact (recoverPair ok valid bind eq).symm

theorem sameLeaf {K : Hash} {i : Nat} {x u : Node} {xs ys : List Node}
    (shape : xs.length = ys.length)
    (ok : (climb K i x xs).fits) (valid : (climb K i u ys).fits)
    (bind : Binds K (frames K i x xs) (frames K i u ys))
    (eq : climb K i x xs = climb K i u ys) : x = u ∧ xs = ys := by
  induction xs generalizing i x u ys with
  | nil =>
    cases ys with
    | nil => exact ⟨eq,rfl⟩
    | cons => contradiction
  | cons y xs ih =>
    cases ys with
    | nil => contradiction
    | cons v ys =>
      rw [frames,frames] at bind
      rw [climb,climb] at eq
      rw [climb] at ok valid
      obtain ⟨first,others⟩ := headBind bind
      obtain ⟨parent,tail⟩ := ih (Nat.succ.inj shape) ok valid others eq
      simp only [Node.fits,climbWork] at ok valid
      have one : (step K i x y).fits := by unfold Node.fits; omega
      have two : (step K i u v).fits := by unfold Node.fits; omega
      obtain ⟨a,b⟩ := stepBind one two first parent
      exact ⟨a,by rw [b,tail]⟩

end Ghost.Range

#print axioms Ghost.Range.level
#print axioms Ghost.Range.direction
#print axioms Ghost.Range.stepWork
#print axioms Ghost.Range.climbWork
#print axioms Ghost.Range.leftBound
#print axioms Ghost.Range.stepBind
#print axioms Ghost.Range.sameLeaf

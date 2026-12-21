import RangeBinding

namespace Ghost.Range

def weight (xs : List Node) := (xs.map Node.work).sum

theorem weightCons (x : Node) (xs : List Node) : weight (x::xs) = x.work + weight xs := by
  rw [weight,List.map_cons,List.sum_cons]
  rfl

theorem weightAppend (xs ys : List Node) : weight (xs++ys) = weight xs + weight ys := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih => rw [List.cons_append,weightCons,weightCons,ih,Nat.add_assoc]

def combine (K : Hash) (x : Node) : List Node → Node
  | [] => x
  | y::ys => merge K x (combine K y ys)

def joins (K : Hash) (x : Node) : List Node → List Bytes
  | [] => []
  | y::ys => nodeInput x (combine K y ys) :: joins K y ys

def checkedParent (K : Hash) (x y : Node) : Option Node :=
  if x.work+y.work < capacity then some (merge K x y) else none

def checkedBag (K : Hash) (x : Node) : List Node → Option Node
  | [] => if x.work < capacity then some x else none
  | y::ys => (checkedBag K y ys).bind (checkedParent K x)

variable {K : Hash} {a b : Node} {xs ys : List Node}

theorem sumBag (K : Hash) (x : Node) (xs : List Node) :
    (combine K x xs).work = weight (x::xs) := by
  induction xs generalizing x with
  | nil => simp [combine,weight]
  | cons y ys ih => rw [combine,weightCons,merge,ih]

theorem bagSafe (K : Hash) (x : Node) (xs : List Node) :
    checkedBag K x xs = if weight (x::xs) < capacity then some (combine K x xs) else none := by
  induction xs generalizing x with
  | nil => simp [combine,checkedBag,weight]
  | cons y ys ih =>
    rw [checkedBag,ih,weightCons x,combine]
    split
    · rw [Option.bind_some,checkedParent,sumBag]
    · rw [Option.bind_none,if_neg (by omega : ¬x.work+weight (y::ys) < capacity)]

theorem samePeaks (matchLen : xs.length = ys.length)
    (ok : (combine K a xs).fits) (valid : (combine K b ys).fits)
    (bind : Binds K (joins K a xs) (joins K b ys))
    (eq : combine K a xs = combine K b ys) : a = b ∧ xs = ys := by
  induction xs generalizing a b ys with
  | nil =>
    cases ys with
    | nil => exact ⟨eq,rfl⟩
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [joins,joins] at bind
      rw [combine] at ok valid
      rw [combine,combine] at eq
      obtain ⟨top,rest⟩ := headBind bind
      obtain ⟨first,others⟩ := recoverPair ok valid top eq
      obtain ⟨second,tail⟩ := ih (Nat.succ.inj matchLen)
        (childrenFit ok).2 (childrenFit valid).2 rest others
      exact ⟨first,by rw [second,tail]⟩

end Ghost.Range

#print axioms Ghost.Range.weightCons
#print axioms Ghost.Range.weightAppend
#print axioms Ghost.Range.sumBag
#print axioms Ghost.Range.bagSafe
#print axioms Ghost.Range.samePeaks

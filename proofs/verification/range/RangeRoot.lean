import CheckedWork

namespace Ghost.Range

def bag (K : Hash) : List Node → Node
  | [] => ⟨0,0⟩
  | x::xs => combine K x xs

def bagInputs (K : Hash) : List Node → List Bytes
  | [] => []
  | x::xs => joins K x xs

def commit (K : Hash) (n : Nat) (xs : List Node) := K (rootInput n (bag K xs))

def bagFrames (K : Hash) (n : Nat) (xs : List Node) :=
  rootInput n (bag K xs) :: bagInputs K xs

def runBag (K : Hash) : List Node → Option Node
  | [] => none
  | x::xs => checkedBag K x xs

theorem bagWeight (K : Hash) (xs : List Node) : (bag K xs).work = weight xs := by
  cases xs with
  | nil => rfl
  | cons x xs => exact sumBag K x xs

theorem runExact (K : Hash) {xs : List Node} (full : xs ≠ []) :
    runBag K xs = if weight xs < capacity then some (bag K xs) else none := by
  cases xs with
  | nil => contradiction
  | cons x xs => exact bagSafe K x xs

theorem bagUnique {K : Hash} {xs ys : List Node}
    (length : xs.length = ys.length)
    (ok : (bag K xs).fits) (valid : (bag K ys).fits)
    (bind : Binds K (bagInputs K xs) (bagInputs K ys))
    (eq : bag K xs = bag K ys) : xs = ys := by
  cases xs with
  | nil => exact (List.eq_nil_of_length_eq_zero length.symm).symm
  | cons x xs =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨first,rest⟩ := samePeaks (K := K) (a := x) (b := y) (xs := xs) (ys := ys)
        (Nat.succ.inj length) ok valid bind eq
      rw [first,rest]

theorem openingCount {K : Hash} {n m : Nat} {xs ys : List Node}
    (nx : n < 2^64) (my : m < 2^64) (ok : weight xs < capacity) (valid : weight ys < capacity)
    (bind : Binds K (bagFrames K n xs) (bagFrames K m ys))
    (eq : commit K n xs = commit K m ys) :
    n = m ∧ (xs.length = ys.length → xs = ys) := by
  have left : (bag K xs).fits := by rw [Node.fits,bagWeight]; exact ok
  have right : (bag K ys).fits := by rw [Node.fits,bagWeight]; exact valid
  obtain ⟨root,other⟩ := headBind bind
  obtain ⟨count,all⟩ := recoverRoot nx my left right (root eq)
  exact ⟨count,fun len => bagUnique len left right other all⟩

end Ghost.Range

#print axioms Ghost.Range.bagWeight
#print axioms Ghost.Range.runExact
#print axioms Ghost.Range.bagUnique
#print axioms Ghost.Range.openingCount

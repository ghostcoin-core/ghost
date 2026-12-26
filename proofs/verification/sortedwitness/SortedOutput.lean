import SortedLevels

namespace Ghost.SortedWitness

abbrev Fetch := Nat → Nat → Nat
abbrev Encode := Nat → List Nat

def mapReader (r : Rules) (xs : List Leaf) : Fetch :=
  fun l => read r l (maps r xs l)

def selected (r : Rules) (xs : List Leaf) : Fetch :=
  if dense xs then fun l => get r l (table r xs l) else mapReader r xs

theorem fallback (r : Rules) (xs : List Leaf)
    (gap : ∃ p ∈ positions xs, xs.length ≤ p) : selected r xs = mapReader r xs := by
  simp [selected, (rejectGap xs).mpr gap]

theorem allReads (r : Rules) (xs : List Leaf) (valid : uniqueWalk [] (positions xs) = true) :
    selected r xs = mapReader r xs := by
  unfold selected
  split
  next choose =>
    funext l i
    rw [sameRead,allLevels r valid choose]
    rfl
  · rfl

theorem readsByOrder (r : Rules) (xs : List Leaf) (valid : uniqueWalk [] (positions xs) = true)
    (keys : Nat → List Nat)
    (complete : ∀ l < height, ∀ i, i ∈ keys l ↔ iterated r xs keys l i ≠ none)
    (l : Nat) (h : l ≤ height) :
    selected r xs l = read r l (iterated r xs keys l) := by
  rw [allReads r xs valid, anyOrder r xs keys complete l h]
  rfl

def index5 (n : Nat) : List Nat :=
  [(n >>> 32) % 256, (n >>> 24) % 256, (n >>> 16) % 256, (n >>> 8) % 256, n % 256]

theorem indexOrder (n : Nat) (fit : n < 2^40) :
    (index5 n).foldl (fun p b => p*256 + b) 0 = n := by
  simp only [index5, List.foldl_cons, List.foldl_nil, Nat.shiftRight_eq_div_pow]
  omega

def path (fetch : Fetch) (encode : Encode) (level pos : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => encode (fetch level (sibling pos)) ++ path fetch encode (level+1) (step pos) n

-- The original witness contains a sibling at each increasing height,
-- chosen by the shifted position, including any default nodes.
def directPath (fetch : Fetch) (encode : Encode) (pos : Nat) (l : Nat) :=
  encode (fetch l ((pos >>> l) ^^^ 1))

theorem everySibling (f : Fetch) (encode : Encode) (pos l n : Nat) :
    path f encode l (pos >>> l) n =
    (List.range' l n).flatMap (directPath f encode pos) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [path, step, ←Nat.shiftRight_add, ih, List.range'_succ, List.flatMap_cons]
    rfl

def record (f : Fetch) (encode : Encode) (e : Leaf) :=
  witnessBytes e.payload (index5 e.pos) (path f encode 0 e.pos height)

def originalRecord (f : Fetch) (encode : Encode) (e : Leaf) :=
  e.payload ++ (index5 e.pos ++ (List.range 40).flatMap (directPath f encode e.pos))

theorem recordOrder (f : Fetch) (encode : Encode) :
    record f encode = originalRecord f encode := by
  funext e
  have h := everySibling f encode e.pos 0 40
  rw [Nat.shiftRight_zero, ←List.range_eq_range'] at h
  simp only [record, witnessBytes, height, h, originalRecord, List.append_assoc]

theorem recordAt (r : Rules) (encode : Encode) (xs : List Leaf)
    (valid : uniqueWalk [] (positions xs) = true) (i : Nat) (e : Leaf)
    (rank : xs[i]? = some e) :
    (xs.map (record (selected r xs) encode))[i]? =
      some (originalRecord (mapReader r xs) encode e) ∧
    (xs.map Leaf.key)[i]? = some e.key := by
  simp [List.getElem?_map, rank, allReads r xs valid, recordOrder]

theorem pathSize (f : Fetch) (encode : Encode) (word : ∀ h, (encode h).length = 32)
    (pos l n : Nat) : (path f encode l pos n).length = n*32 := by
  induction n generalizing pos l with
  | zero => rfl
  | succ n ih =>
    rw [path, List.length_append, word, ih]
    omega

theorem recordSize (f : Fetch) (encode : Encode) (word : ∀ h, (encode h).length = 32)
    (e : Leaf) : (record f encode e).length = e.payload.length + 5 + 1280 := by
  simp only [record, witnessBytes, List.length_append, pathSize f encode word]
  rfl

inductive Result where
  | mismatch (built stored : Nat)
  | emitted (records : List (List Nat)) (keys : List Nat) (root : Nat)
  deriving DecidableEq

def assemble (f : Fetch) (encode : Encode) (xs : List Leaf) (stored : Nat) :=
  let built := f height 0
  if matching stored built then .emitted (xs.map (record f encode)) (xs.map Leaf.key) built
  else Result.mismatch built stored

def prior (r : Rules) (encode : Encode) (xs : List Leaf) (stored : Nat) :=
  let f := mapReader r xs
  if stored ≠ f 40 0 then Result.mismatch (f 40 0) stored
  else .emitted (xs.map (originalRecord f encode)) (xs.map Leaf.key) (f 40 0)

theorem exactOutput (r : Rules) (encode : Encode) (xs : List Leaf) (stored : Nat)
    (valid : uniqueWalk [] (positions xs) = true) :
    assemble (selected r xs) encode xs stored = prior r encode xs stored := by
  rw [allReads r xs valid]
  simp [assemble, prior, matching, height, recordOrder]

theorem refusesRoot (f : Fetch) (encode : Encode) (xs : List Leaf) (stored : Nat)
    (wrong : stored ≠ f 40 0) :
    assemble f encode xs stored = .mismatch (f 40 0) stored := by
  simp [assemble, height, matching, wrong]

theorem acceptsRoot (f : Fetch) (encode : Encode) (xs : List Leaf) :
    assemble f encode xs (f 40 0) =
    .emitted (xs.map (record f encode)) (xs.map Leaf.key) (f 40 0) := by
  simp [assemble,height,matching]

#print axioms fallback
#print axioms allReads
#print axioms readsByOrder
#print axioms indexOrder
#print axioms everySibling
#print axioms recordOrder
#print axioms recordAt
#print axioms pathSize
#print axioms recordSize
#print axioms exactOutput
#print axioms refusesRoot
#print axioms acceptsRoot

end Ghost.SortedWitness

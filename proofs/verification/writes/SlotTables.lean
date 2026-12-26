import SlotLayout

namespace Ghost.Writes.IndexSlots

-- All words are labels. The same deterministic function is used on both
-- sides. Equality here requires no disjointness or binding hypothesis.
abbrev Derive := List Nat → Nat
abbrev Address := Coordinate → Nat

def frame (tag suffix : List Nat) := tag.length % 256 :: (tag ++ suffix)

-- The previous key helper prepended one selector byte and concatenated
-- the remaining byte slices. Write its five-byte position independently.
def be40 (n : Nat) :=
  [n / 2^32 % 256, n / 2^24 % 256, n / 2^16 % 256, n / 2^8 % 256, n % 256]

def original : Coordinate → List Nat
  | .count => [0]
  | .leaf i f => 1 :: (be40 i ++ [f % 256])
  | .node l i => 2 :: (l % 256 :: be40 i)
  | .indexRoot => [3]
  | .branch i f => 4 :: (be40 i ++ [f % 256])

theorem positionBytes (n : Nat) : five n = be40 n := by
  simp [five, be40, Nat.shiftRight_eq_div_pow]

theorem sameBytes (q : Coordinate) : parts q = original q := by
  cases q <;> simp [parts, original, positionBytes]

def direct (derive : Derive) (tag : List Nat) : Address :=
  fun q => derive (frame tag (original q))

def slot (derive : Derive) (tag : List Nat) : Address :=
  fun q => derive (frame tag (parts q))

theorem sameSlot (derive : Derive) (tag : List Nat) : slot derive tag = direct derive tag := by
  funext q
  rw [slot, direct, sameBytes]

abbrev Grid := List (List Nat)

def fill (rows cols : Nat) (f : Nat → Nat → Nat) : Grid :=
  List.ofFn (fun r : Fin rows => List.ofFn (fun c : Fin cols => f r.val c.val))

def getCell (grid : Grid) (r c : Nat) : Option Nat :=
  grid[r]?.bind (fun row => row[c]?)

theorem dimensions (rows cols : Nat) (f : Nat → Nat → Nat) :
    (fill rows cols f).length = rows ∧ ∀ row ∈ fill rows cols f, row.length = cols := by
  simp [fill, List.mem_ofFn]

theorem filled (rows cols r c : Nat) (f : Nat → Nat → Nat)
    (hr : r < rows) (hc : c < cols) :
    getCell (fill rows cols f) r c = some (f r c) := by
  simp [getCell, fill, hr, hc]

theorem outside (rows cols r c : Nat) (f : Nat → Nat → Nat)
    (h : rows ≤ r ∨ cols ≤ c) : getCell (fill rows cols f) r c = none := by
  by_cases inRows : r < rows
  · have off : ¬c < cols := by omega
    simp [getCell, fill, inRows, off]
  · simp [getCell, fill, inRows]

structure Table where
  count : Nat
  indexRoot : Nat
  nodes : Grid
  branches : Grid

def prepare (f : Address) : Table :=
  ⟨f .count, f .indexRoot, fill nodeRows nodeColumns (fun l i => f (.node l i)),
   fill branchRows branchColumns (fun i field => f (.branch i field))⟩

def size (t : Table) := 2 + t.nodes.flatten.length + t.branches.flatten.length

theorem allocated (rows cols : Nat) (f : Nat → Nat → Nat) :
    (fill rows cols f).flatten.length = rows * cols := by
  have total (grid : Grid) (ok : ∀ row ∈ grid, row.length = cols) :
      grid.flatten.length = grid.length * cols := by
    induction grid with
    | nil => simp
    | cons a tail ih =>
      obtain ⟨h, rest⟩ := List.forall_mem_cons.mp ok
      simp [h, ih rest, Nat.add_mul, Nat.add_comm]
  have shape := dimensions rows cols f
  rw [total _ shape.2, shape.1]

theorem fixedBudget (f : Address) : size (prepare f) = 132 := by
  simp only [size, prepare, allocated]
  decide

theorem nodeBound (l i : Nat) :
    nodeHit l i = true ↔ l < nodeRows ∧ i < nodeColumns := by
  simp [nodeHit, depth, nodeRows]
  omega

theorem branchBound (i field : Nat) :
    branchHit i field = true ↔ i < branchRows ∧ field < branchColumns := by
  simp [branchHit]

theorem upperPair (l : Nat) (h : l ≤ 40) :
    nodeHit l 0 = true ∧ nodeHit l 1 = true ∧ nodeHit l 2 = false := by
  simp [nodeHit, nodeColumns, depth, h]

theorem criticalRange (i f : Nat) :
    branchHit i f = true ↔ i < 16 ∧ f < 3 := by
  simp [branchHit, branchRows, branchColumns]

-- A failed indexing operation is observable as none. In every case the
-- ordinary key, including the direct fallback, is present.
def select (t : Table) (f : Address) : Coordinate → Option Nat
  | .count => some t.count
  | .indexRoot => some t.indexRoot
  | .node l i => if nodeHit l i then getCell t.nodes l i else some (f (.node l i))
  | .branch i k => if branchHit i k then getCell t.branches i k else some (f (.branch i k))
  | .leaf i k => some (f (.leaf i k))

theorem nodeFallback (t : Table) (f : Address) (l i : Nat)
    (off : 40 < l ∨ 1 < i) : select t f (.node l i) = some (f (.node l i)) := by
  have miss : nodeHit l i = false := by simp [nodeHit, depth, nodeColumns]; omega
  simp [select, miss]

theorem branchFallback (t : Table) (f : Address) (i k : Nat)
    (off : 16 ≤ i ∨ 3 ≤ k) : select t f (.branch i k) = some (f (.branch i k)) := by
  have miss : branchHit i k = false := by simp [branchHit, branchRows, branchColumns]; omega
  simp [select, miss]

theorem hitOrFallback (f : Address) (q : Coordinate) :
    select (prepare f) f q = some (f q) := by
  cases q with
  | count | indexRoot | leaf => rfl
  | node l i =>
    rw [select]
    split
    · rename_i hit
      obtain ⟨a,b⟩ := (nodeBound l i).mp hit
      exact filled _ _ l i (fun x y => f (.node x y)) a b
    · rfl
  | branch i k =>
    rw [select]
    split
    · rename_i hit
      obtain ⟨a,b⟩ := (branchBound i k).mp hit
      exact filled _ _ i k (fun x y => f (.branch x y)) a b
    · rfl

def optimized (derive : Derive) (tag : List Nat) : Address :=
  let f := slot derive tag
  fun q => (select (prepare f) f q).getD 0

theorem sameAddress (derive : Derive) (tag : List Nat) :
    optimized derive tag = direct derive tag := by
  funext q
  simp [optimized, hitOrFallback, sameSlot]

#print axioms positionBytes
#print axioms sameBytes
#print axioms sameSlot
#print axioms dimensions
#print axioms filled
#print axioms outside
#print axioms allocated
#print axioms fixedBudget
#print axioms nodeBound
#print axioms branchBound
#print axioms upperPair
#print axioms criticalRange
#print axioms nodeFallback
#print axioms branchFallback
#print axioms hitOrFallback
#print axioms sameAddress

end Ghost.Writes.IndexSlots

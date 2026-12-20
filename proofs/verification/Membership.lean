import Leaf

/- A path has one bit per level, bottom up. Both the 32-level tree and
   the 40-level holding interval use this shape. A witness supplies the
   two child byte strings, the direction and the output at every level. -/
namespace Ghost.Opening

structure Path where
  right : Nat → Bool
  sibling : Nat → List Nat

def Path.pos (p : Path) : Nat → Nat
  | 0 => 0
  | n+1 => p.pos n + if p.right n then 2^n else 0

theorem positionBound (p : Path) (depth : Nat) : p.pos depth < 2^depth := by
  induction depth with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [Path.pos, Nat.pow_succ]
    split <;> omega

theorem previousPosition {a b : Path} {n : Nat} (same : a.pos (n+1) = b.pos (n+1)) :
    a.right n = b.right n ∧ a.pos n = b.pos n := by
  have ba := positionBound a n
  have bb := positionBound b n
  rw [Path.pos, Path.pos] at same
  cases ea : a.right n <;> cases eb : b.right n <;>
    simp only [ea, eb, Bool.false_eq_true, if_false, if_true, Nat.add_zero] at same <;>
    first | exact ⟨rfl, by omega⟩ | omega

def nodeMessage (tag : List Nat) (n : Nat) (right : Bool) (child : Digest) (other : List Nat) :=
  tag ++ [n] ++ (if right then other ++ digestList child else digestList child ++ other)

def Path.fold (K : Hash) (tag : List Nat) (p : Path) (leaf : Digest) : Nat → Digest
  | 0 => leaf
  | n+1 => K (nodeMessage tag n (p.right n) (p.fold K tag leaf n) (p.sibling n))

def Path.parentInput (K : Hash) (tag : List Nat) (p : Path) (leaf : Digest) (n : Nat) :=
  nodeMessage tag n (p.right n) (p.fold K tag leaf n) (p.sibling n)

-- Binding is required only for these particular messages on the paths
-- being compared. No global injectivity of a fixed-size digest is assumed.
def Agrees (K : Hash) (x y : List Nat) := K x = K y → x = y

def PathBinding (K : Hash) (tag : List Nat) (depth : Nat)
    (a b : Path) (x y : Digest) : Prop :=
  ∀ n < depth, Agrees K (a.parentInput K tag x n) (b.parentInput K tag y n)

def Sized (p : Path) (depth : Nat) := ∀ n < depth, (p.sibling n).length = 32

theorem equalLeaf {K tag a b x y depth}
    (lenA : Sized a depth) (lenB : Sized b depth)
    (binding : PathBinding K tag depth a b x y)
    (pos : a.pos depth = b.pos depth)
    (root : a.fold K tag x depth = b.fold K tag y depth) :
    x = y := by
  induction depth with
  | zero => exact root
  | succ n ih =>
    obtain ⟨side, lower⟩ := previousPosition pos
    have messages := binding n (by omega) root
    unfold Path.parentInput nodeMessage at messages
    have children := List.append_cancel_left messages
    rw [side] at children
    apply ih (fun i h => lenA i (by omega)) (fun i h => lenB i (by omega))
      (fun i h => binding i (by omega)) lower
    apply digestEq
    split at children
    · exact List.append_inj_right children
        ((lenA n (by omega)).trans (lenB n (by omega)).symm)
    · exact List.append_inj_left children (by simp only [digestList, vector, List.length_ofFn])

def levelRow (start n : Nat) := start + n * rounds
def leftChild (tag : List Nat) (t : Trace) (r : Nat) := linkAt t r (tag.length + 1)
def rightChild (tag : List Nat) (t : Trace) (r : Nat) := linkAt t r (tag.length + 1 + 32)
def goesRight (t : Trace) (r : Nat) := decide (t r directionColumn = 1)

def tracePath (tag : List Nat) (t : Trace) (start : Nat) : Path where
  right n := goesRight t (levelRow start n)
  sibling n :=
    let row := levelRow start n
    vector (if goesRight t row then leftChild tag t row else rightChild tag t row)

theorem traceSized (tag t start depth) : Sized (tracePath tag t start) depth := by
  intro n _
  simp only [tracePath, vector, List.length_ofFn]

def combineChild (flag l r : Nat) :=
  (l + flag * (r + modulus - l)) % modulus

def nodeHash (K : Hash) (tag : List Nat) (t : Trace) (row n : Nat) :=
  K (tag ++ [n] ++ (vector (leftChild tag t row) ++ vector (rightChild tag t row)))

structure Level (K : Hash) (tag : List Nat) (t : Trace) (row n : Nat) : Prop where
  canonical : t row directionColumn < modulus
  boolean : bit (t row directionColumn)
  leftBytes : Bytes32 (leftChild tag t row)
  rightBytes : Bytes32 (rightChild tag t row)
  selected : ∀ j, combineChild (t row directionColumn)
    (pairLE (leftChild tag t row) j) (pairLE (rightChild tag t row) j) = digestAt t (row - 1) j
  evaluated : Reports t (row + rounds - 1) (nodeHash K tag t row n)

theorem binary {x : Nat} (small : x < modulus) (h : bit x) : x = 0 ∨ x = 1 := by
  have z := zeroProduct h
  unfold modulus at *
  omega

theorem smallPair {w : Word} (h : Bytes32 w) (j : Fin 16) : pairLE w j < modulus := by
  have lo := h (2*j.val) (by omega)
  have hi := h (2*j.val+1) (by omega)
  unfold pairLE modulus
  omega

theorem childBytes {K tag t row n child}
    (h : Level K tag t row n) (input : Reports t (row - 1) child) :
    vector (if goesRight t row then rightChild tag t row else leftChild tag t row) =
      digestList child := by
  rcases binary h.canonical h.boolean with bit0 | bit1
  · rw [if_neg (by simp [goesRight, bit0])]
    apply vectorEq
    apply unpack h.leftBytes (digestBound child)
    intro j
    have eq := (h.selected j).trans (input j)
    simpa only [combineChild, bit0, Nat.zero_mul, Nat.add_zero] using eq
  · rw [if_pos (by simp [goesRight, bit1])]
    apply vectorEq
    apply unpack h.rightBytes (digestBound child)
    intro j
    have eq := (h.selected j).trans (input j)
    have l := smallPair h.leftBytes j
    have r := smallPair h.rightBytes j
    rw [combineChild, bit1, Nat.one_mul] at eq
    unfold modulus at *
    omega

theorem levelOutput {K tag t row n child} (h : Level K tag t row n)
    (input : Reports t (row - 1) child) :
    Reports t (row + rounds - 1)
      (K (nodeMessage tag n (goesRight t row) child
        (vector (if goesRight t row then leftChild tag t row else rightChild tag t row)))) := by
  have fromChild := childBytes h input
  have out := h.evaluated
  unfold nodeMessage
  rw [←fromChild]
  cases goesRight t row <;> exact out

def TreeRows (K : Hash) (tag : List Nat) (t : Trace) (start depth : Nat) :=
  ∀ i < depth, Level K tag t (levelRow start i) i

theorem traceRoot {K tag t start depth leaf}
    (h : TreeRows K tag t start depth) (input : Reports t (start - 1) leaf) :
    Reports t (levelRow start depth - 1)
      ((tracePath tag t start).fold K tag leaf depth) := by
  induction depth with
  | zero => simpa only [levelRow, Nat.zero_mul, Nat.add_zero, Path.fold] using input
  | succ n ih =>
    have next := levelOutput (h n (by omega)) (ih (fun i hi => h i (by omega)))
    rw [show levelRow start (n+1) = levelRow start n + rounds by
          rw [levelRow, levelRow, Nat.succ_mul, Nat.add_assoc]]
    exact next

def Use.path (u : Use) :=
  let p := plan u.kind
  tracePath p.treeTag u.witness p.treeRow

def Use.route (u : Use) :=
  match u.kind with
  | .coinV2 => coinRoute
  | .dataV2 => dataRoute

structure MemberRows (K : Hash) (u : Use) : Prop where
  proof : Verified K u
  leaf : InputRows K u
  tree : TreeRows K (plan u.kind).treeTag u.witness (plan u.kind).treeRow treeDepth
  published : Published u.witness (levelRow (plan u.kind).treeRow treeDepth - 1)
      (u.packet.publicAt u.route) (plan u.kind).rootOutput

def treeDomain : Kind → List Nat
  | .coinV2 => nodeCoinTree
  | .dataV2 => nodeDataTree

theorem memberRoot {K u} (m : MemberRows K u) :
    u.packet.digest nodeRoot =
      u.path.fold K (treeDomain u.kind) (u.input.commitment K) nodeDepth := by
  have h := traceRoot m.tree (actualInput m.proof m.leaf)
  have route : Routes u.route (plan u.kind).rootOutput 32 (raw nodeRoot) := by
    unfold Use.route
    cases u.kind with
    | coinV2 => exact coinRootRoute
    | dataV2 => exact dataRootRoute
  have tags : (plan u.kind).treeTag = treeDomain u.kind := by cases u.kind <;> rfl
  have answer := readOutput (x := u.packet) route m.published h
  change u.packet.digest nodeRoot =
    u.path.fold K (plan u.kind).treeTag (u.input.commitment K) treeDepth at answer
  rw [tags] at answer
  exact answer

end Ghost.Opening
#print axioms Ghost.Opening.positionBound
#print axioms Ghost.Opening.previousPosition
#print axioms Ghost.Opening.equalLeaf
#print axioms Ghost.Opening.binary
#print axioms Ghost.Opening.childBytes
#print axioms Ghost.Opening.levelOutput
#print axioms Ghost.Opening.traceRoot
#print axioms Ghost.Opening.memberRoot

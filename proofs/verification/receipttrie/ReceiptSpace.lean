import ReceiptBuffer

/- Logical bytes held in the shared encoding vector. Capacity policy,
   allocator metadata, stack frames and the caller's input/output are
   outside this count. -/
namespace Ghost.ReceiptTrie

def refBytes (hash : Digest) (child : Option Bytes) :=
  match child with
  | none => [128]
  | some body => reference hash body

def hashSize (hash : Digest) := ∀ x, (hash x).length = 32

theorem finishedRefs {hash} (size : hashSize hash) (refs : List (Option Bytes)) :
    (refs.flatMap (refBytes hash)).length ≤ 33 * refs.length := by
  induction refs with
  | nil => simp
  | cons c cs ih =>
    have bound : (refBytes hash c).length ≤ 33 := by
      cases c with
      | none => simp [refBytes]
      | some b => exact referenceWidth hash b (size b)
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem pathSize {p : Bytes} (small : p.length ≤ 18) (leaf) :
    (encodePath leaf p).length ≤ 11 := by
  unfold encodePath
  dsimp only
  split <;> simp only [List.length_cons, compactSize] <;> omega

theorem valueSize {v : Bytes} (bound : v.length < 2^64) :
    (string v).length ≤ 9 + v.length := by
  have h := (headerBounds bound 128).2
  unfold string
  split
  · omega
  · rw [List.length_append]; omega

-- The parent holds a nine-byte reservation and either an extension
-- path or the slots already produced before the pending child.
inductive Pending where
  | branch (done : List (Option Bytes)) (room : done.length ≤ 15)
  | extension (path : Bytes) (short : path.length ≤ 18)

def held (hash : Digest) : Pending → Nat
  | .branch done _ => 9 + (done.flatMap (refBytes hash)).length
  | .extension p _ => 9 + (encodePath false p).length

theorem parentSize {hash} (size : hashSize hash) (p : Pending) : held hash p ≤ 504 := by
  cases p with
  | branch refs room =>
    have h := finishedRefs size refs
    rw [held]
    omega
  | extension path short =>
    have h := pathSize short false
    rw [held]
    omega

theorem parentsSize {hash} (size : hashSize hash) (parents : List Pending) :
    (parents.map (held hash)).sum ≤ parents.length * 504 := by
  induction parents with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have h := parentSize size p
    omega

inductive Current (largest : Nat) where
  | leaf (path value : Bytes) (short : path.length ≤ 18) (bound : value.length ≤ largest)
  | extension (path node : Bytes) (short : path.length ≤ 18)
  | branch (slots : List (Option Bytes)) (limit : slots.length ≤ 16)

def active {largest} (hash : Digest) : Current largest → Nat
  | .leaf path value _ _ => 9 + (encodePath true path).length + (string value).length
  | .extension path node _ => 9 + (encodePath false path).length + (reference hash node).length
  | .branch slots _ => 9 + (slots.flatMap (refBytes hash)).length + 1

theorem currentSize {hash largest} (size : hashSize hash) (bound : largest < 2^64)
    (node : Current largest) : active hash node ≤ max 538 (29 + largest) := by
  cases node with
  | leaf p v short fits =>
    have h := pathSize short true
    have n := valueSize (v := v) (by omega)
    rw [active]
    omega
  | extension p b short =>
    have h := pathSize short false
    have n := referenceWidth hash b (size b)
    rw [active]
    omega
  | branch slots limit =>
    have h := finishedRefs size slots
    rw [active]
    omega

-- Each descent consumes a nonempty path or one branch nibble.
theorem depthLimit {i} (validIndex : i < 2^64) (steps : List Bytes)
    (progress : ∀ s ∈ steps, s ≠ []) (remaining : Bytes)
    (route : key i = steps.flatten ++ remaining) : steps.length ≤ 18 := by
  have short := (keyBounds validIndex).2.1
  have total : steps.length ≤ steps.flatten.length := by
    clear route
    induction steps with
    | nil => simp
    | cons a rest ih =>
      have pos : a.length ≠ 0 := by simpa using progress a (by simp)
      have bound := ih (fun s hs => progress s (by simp [hs]))
      rw [List.flatten_cons, List.length_append, List.length_cons]
      omega
  rw [route, List.length_append] at short
  omega

theorem scratchLength {hash largest i} (size : hashSize hash) (bound : largest < 2^64)
    (validIndex : i < 2^64) (steps : List Bytes) (progress : ∀ s ∈ steps, s ≠ [])
    (remaining : Bytes) (route : key i = steps.flatten ++ remaining)
    (parents : List Pending) (frames : parents.length = steps.length) (node : Current largest) :
    (parents.map (held hash)).sum + active hash node ≤ 9072 + max 538 (29 + largest) := by
  have depth := depthLimit validIndex steps progress remaining route
  have above := parentsSize size parents
  have now := currentSize size bound node
  omega

end Ghost.ReceiptTrie

#print axioms Ghost.ReceiptTrie.finishedRefs
#print axioms Ghost.ReceiptTrie.pathSize
#print axioms Ghost.ReceiptTrie.valueSize
#print axioms Ghost.ReceiptTrie.parentSize
#print axioms Ghost.ReceiptTrie.parentsSize
#print axioms Ghost.ReceiptTrie.currentSize
#print axioms Ghost.ReceiptTrie.depthLimit
#print axioms Ghost.ReceiptTrie.scratchLength

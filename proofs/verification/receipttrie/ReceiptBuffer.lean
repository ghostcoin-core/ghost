import ReceiptBranches

namespace Ghost.ReceiptTrie

abbrev Bytes := List Nat
abbrev Digest := Bytes → Bytes

def header (base n : Nat) : Bytes :=
  if n < 56 then [base + n]
  else (base + 55 + positionWidth n) :: fixed (positionWidth n) n

def packet (body : Bytes) := header 192 body.length ++ body

def string (value : Bytes) :=
  if value.length = 1 ∧ value.headD 0 < 128 then value
  else header 128 value.length ++ value

def reference (hash : Digest) (node : Bytes) :=
  if node.length < 32 then node else string (hash node)

def pairs : List Nat → Bytes
  | a :: b :: rest => (a*16+b) :: pairs rest
  | _ => []

def compact (leaf : Bool) (path : List Nat) :=
  let flag := if leaf then 32 else 0
  if path.length % 2 = 1 then
    (flag + 16 + path.headD 0) :: pairs path.tail
  else flag :: pairs path

def encodePath (leaf : Bool) (path : List Nat) :=
  let n := 1 + path.length / 2
  let body := compact leaf path
  if n > 1 then (128 + n) :: body else body

theorem pairsSize (path : List Nat) : (pairs path).length = path.length / 2 := by
  induction path using pairs.induct with
  | case1 a b rest ih =>
    rw [pairs, List.length_cons, List.length_cons, List.length_cons, ih]
    omega
  | case2 xs h => cases xs with
    | nil => rfl
    | cons x xs => cases xs with
      | nil => simp [pairs]
      | cons y ys => exact False.elim (h x y ys rfl)

theorem compactSize (leaf path) : (compact leaf path).length = 1 + path.length / 2 := by
  cases leaf <;> simp only [compact, Bool.false_eq_true, if_false, if_true]
  all_goals split <;> simp only [List.length_cons, pairsSize, List.length_tail] <;> omega

theorem compactHead {path} (leaf) (digitsOk : ∀ x ∈ path, x < 16) :
    (compact leaf path).headD 0 < 128 := by
  have bound : path.headD 0 < 16 := by
    cases path with
    | nil => decide
    | cons x xs => exact digitsOk x (by simp)
  cases leaf <;> simp only [compact, Bool.false_eq_true, if_false, if_true]
  all_goals split <;> simp only [List.headD_cons] <;> omega

theorem compactRlp {path : List Nat} (leaf) (small : path.length ≤ 18)
    (digitsOk : ∀ x ∈ path, x < 16) :
    encodePath leaf path = string (compact leaf path) := by
  have first := compactHead leaf digitsOk
  have limit : 1 + path.length / 2 < 56 := by omega
  unfold string encodePath
  rw [compactSize]
  simp only [header, if_pos limit, List.singleton_append]
  split <;> split <;> first | rfl | omega

-- In a nine-byte reservation, return the index of the first occupied
-- byte and the occupied suffix of the header. The body stays in place.
def fill (base n : Nat) : Nat × Bytes :=
  if n < 56 then (8, [base + n])
  else
    let skip := skipped n
    (skip, (base + 55 + (8 - skip)) :: (fixed 8 n).drop skip)

theorem fillExact (base) {n : Nat} (fits : n < 2^64) :
    (fill base n).2 = header base n ∧
    (fill base n).1 + (fill base n).2.length = 9 ∧ 0 < (fill base n).2.length := by
  unfold fill header
  by_cases small : n < 56
  · simp [small]
  have pos : n ≠ 0 := by omega
  have width := keptWidth pos fits
  have left : 8 - skipped n = positionWidth n := by omega
  simp only [if_neg small, tailBytes pos fits, left, List.length_cons]
  simp [fixed, show skipped n + (positionWidth n + 1) = 9 by omega]

def closed (prior body : Bytes) :=
  let h := fill 192 body.length
  prior ++ List.replicate h.1 0 ++ h.2 ++ body

def offset (prior body : Bytes) :=
  prior.length + 9 - (fill 192 body.length).2.length

def encoded (prior body : Bytes) := (closed prior body).drop (offset prior body)

theorem suffixExact (prior : Bytes) {body : Bytes} (fits : body.length < 2^64) :
    offset prior body = prior.length + (fill 192 body.length).1 ∧
    encoded prior body = packet body := by
  obtain ⟨same, width, _⟩ := fillExact 192 fits
  have start : offset prior body = prior.length + (fill 192 body.length).1 := by
    unfold offset
    omega
  refine ⟨start, ?_⟩
  unfold encoded closed
  rw [start]
  simp only [List.append_assoc]
  rw [← List.drop_drop, List.drop_left]
  have e := List.drop_left (l₁ := List.replicate (fill 192 body.length).1 0)
    (l₂ := (fill 192 body.length).2 ++ body)
  rw [List.length_replicate] at e
  exact e.trans (congrArg (· ++ body) same)

-- copy_within and truncate leave the original parent prefix followed
-- by the inline child. Larger encodings are replaced by a hash string.
def publish (hash : Digest) (prior body : Bytes) :=
  let buf := closed prior body
  let first := offset prior body
  let len := buf.length - first
  if len < 32 then buf.take prior.length ++ (buf.drop first).take len
  else buf.take prior.length ++ string (hash (buf.drop first))

theorem childExact (hash : Digest) (prior : Bytes) {body : Bytes} (fits : body.length < 2^64) :
    publish hash prior body = prior ++ reference hash (packet body) := by
  have view := (suffixExact prior fits).2
  unfold encoded at view
  have size : (closed prior body).length - offset prior body = (packet body).length := by
    rw [← view, List.length_drop]
  have parent : (closed prior body).take prior.length = prior := by
    simp [closed, List.append_assoc]
  simp only [publish, parent, size, view, List.take_length, reference]
  split <;> rfl

theorem referenceWidth (hash : Digest) (node : Bytes) (digestSize : (hash node).length = 32) :
    (reference hash node).length ≤ 33 := by
  unfold reference
  split
  · omega
  · simp [string, digestSize, header]

theorem headerBounds {n : Nat} (fits : n < 2^64) (base : Nat) :
    1 ≤ (header base n).length ∧ (header base n).length ≤ 9 := by
  have h := fillExact base fits
  rw [← h.1]
  omega

end Ghost.ReceiptTrie

#print axioms Ghost.ReceiptTrie.pairsSize
#print axioms Ghost.ReceiptTrie.compactSize
#print axioms Ghost.ReceiptTrie.compactHead
#print axioms Ghost.ReceiptTrie.compactRlp
#print axioms Ghost.ReceiptTrie.fillExact
#print axioms Ghost.ReceiptTrie.suffixExact
#print axioms Ghost.ReceiptTrie.childExact
#print axioms Ghost.ReceiptTrie.referenceWidth
#print axioms Ghost.ReceiptTrie.headerBounds

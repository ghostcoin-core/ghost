import FrozenPrefix

namespace Ghost.FrozenRange

abbrev Bytes := List UInt8
abbrev Files := Nat → Bytes

structure Chunk where
  file : Nat
  start : Nat
  bytes : Bytes
  deriving DecidableEq, Repr

def width (c : Chunk) : Nat := c.bytes.length

def one (files : Files) (a b : Entry) : Chunk :=
  ⟨b.file, origin a b, ((files b.file).drop (origin a b)).take (b.offset - origin a b)⟩

def fromIndex (files : Files) (a : Entry) : List Entry → List Chunk
  | [] => []
  | b :: rest => one files a b :: fromIndex files b rest

def wellIndexed (files : Files) (a : Entry) : List Entry → Prop
  | [] => True
  | b :: rest =>
    origin a b ≤ b.offset ∧ b.offset ≤ (files b.file).length ∧ wellIndexed files b rest

def readable (files : Files) (c : Chunk) : Prop :=
  ((files c.file).drop c.start).take (width c) = c.bytes

def linked (p : Chunk) : List Chunk → Prop
  | [] => True
  | x :: xs => (x.file = p.file → p.start + width p = x.start) ∧ linked x xs

def ordered : List Chunk → Prop
  | [] => True
  | x :: xs => linked x xs

def valid (files : Files) (xs : List Chunk) : Prop :=
  (∀ x ∈ xs, readable files x) ∧ ordered xs

theorem index_length (files : Files) (a : Entry) (entries : List Entry) :
    (fromIndex files a entries).length = entries.length := by
  induction entries generalizing a with
  | nil => rfl
  | cons _ _ ih => simp [fromIndex, ih]

theorem row_endpoint (files : Files) (a b : Entry)
    (lo : origin a b ≤ b.offset) (hi : b.offset ≤ (files b.file).length) :
    (one files a b).start + width (one files a b) = b.offset ∧
    readable files (one files a b) := by
  have size : width (one files a b) = b.offset - origin a b := by
    simp [width, one]
    omega
  unfold readable
  rw [size]
  exact ⟨by simp [one]; omega, rfl⟩

theorem indexed_valid (files : Files) (a : Entry) (entries : List Entry)
    (h : wellIndexed files a entries) :
    valid files (fromIndex files a entries) := by
  induction entries generalizing a with
  | nil => simp [fromIndex, valid, ordered]
  | cons b rest ih =>
    obtain ⟨lo, hi, ht⟩ := h
    obtain ⟨finish, row⟩ := row_endpoint files a b lo hi
    obtain ⟨ok, ord⟩ := ih b ht
    rw [fromIndex]
    constructor
    · simpa only [List.forall_mem_cons] using And.intro row ok
    · cases rest with
      | nil => exact True.intro
      | cons c cs =>
        refine ⟨?_, ord⟩
        intro same
        change c.file = b.file at same
        rw [finish]
        exact ((file_offset b c).1 same.symm).symm

theorem valid_front (files : Files) (xs ys : List Chunk)
    (h : valid files (xs ++ ys)) : valid files xs := by
  have front (p : Chunk) (rows : List Chunk) :
      linked p (rows ++ ys) → linked p rows := by
    induction rows generalizing p with
    | nil => exact fun _ => True.intro
    | cons x xs ih => exact fun z => ⟨z.1, ih x z.2⟩
  constructor
  · exact fun x hx => h.1 x (List.mem_append_left _ hx)
  · cases xs with
    | nil => exact True.intro
    | cons x xs => exact front x xs h.2

def joined (p x : Chunk) : Chunk := ⟨p.file, p.start, p.bytes ++ x.bytes⟩

theorem same_span (files : Files) (p x : Chunk)
    (hp : readable files p) (hx : readable files x) (same : x.file = p.file)
    (next : p.start + width p = x.start) :
    readable files (joined p x) := by
  have hl : width (joined p x) = width p + width x := by simp [width, joined]
  unfold readable
  rw [hl]
  change ((files p.file).drop p.start).take (width p + width x) = p.bytes ++ x.bytes
  rw [List.take_add, List.drop_drop, next, hp, ← same, hx]

theorem span_link (p x : Chunk) (xs : List Chunk)
    (same : x.file = p.file) (next : p.start + width p = x.start)
    (links : linked x xs) : linked (joined p x) xs := by
  cases xs with
  | nil => exact True.intro
  | cons y ys =>
    refine ⟨?_, links.2⟩
    intro he
    change y.file = p.file at he
    have next' := links.1 (he.trans same.symm)
    simp only [joined, width, List.length_append]
    unfold width at next next'
    omega

def emit (entries index : Nat) (p : Chunk) (rest : List Chunk) : List Chunk :=
  if skipSpan (width p) index entries then rest else p :: rest

/-- The pending span already includes item number index-1. The selected
count is the length of sizes. The entry count includes both end points. -/
def gather (entries selected index : Nat) (p : Chunk) : List Chunk → List Chunk
  | [] => emit entries index p []
  | x :: xs =>
    if extendSpan index selected x.file p.file then
      gather entries selected (index+1) (joined p x) xs
    else emit entries index p (gather entries selected (index+1) x xs)

def spans (entries : Nat) (xs : List Chunk) : List Chunk :=
  match xs with
  | [] => []
  | p :: rest => gather entries xs.length 1 p rest

def payload (xs : List Chunk) : Bytes := xs.flatMap Chunk.bytes

theorem emit_bytes (n i : Nat) (p : Chunk) (rest : List Chunk) :
    payload (emit n i p rest) = p.bytes ++ payload rest := by
  unfold emit
  split
  · rename_i h
    have empty : p.bytes = [] := by simpa [width] using (show width p = 0 from by
      simp [skipSpan] at h
      exact h.1)
    simp [empty]
  · rfl

theorem gather_bytes (entries selected index : Nat) (p : Chunk) (xs : List Chunk) :
    payload (gather entries selected index p xs) = p.bytes ++ payload xs := by
  induction xs generalizing index p with
  | nil => exact emit_bytes _ _ _ _
  | cons x xs ih =>
    rw [gather]
    split
    · rw [ih]
      simp [joined, payload]
    · rw [emit_bytes, ih]
      rfl

theorem span_bytes (entries : Nat) (xs : List Chunk) :
    payload (spans entries xs) = payload xs := by
  cases xs with
  | nil => rfl
  | cons x xs => exact gather_bytes _ _ _ _ _

theorem exact_storage (entries : Nat) (xs : List Chunk) :
    (payload (spans entries xs)).length = total width xs := by
  rw [span_bytes]
  unfold payload total
  rw [List.length_flatMap]
  rfl

theorem empty_last (entries index : Nat) :
    skipSpan 0 index (entries+1) = true ↔ index < entries := by simp [skipSpan]

theorem gather_readable (files : Files) (entries selected index : Nat)
    (p : Chunk) (xs : List Chunk) (hp : readable files p)
    (hr : ∀ x ∈ xs, readable files x) (ord : linked p xs) :
    ∀ c ∈ gather entries selected index p xs, readable files c := by
  have emitOk (i : Nat) (v : Chunk) (rows : List Chunk)
      (hv : readable files v) (ok : ∀ x ∈ rows, readable files x) :
      ∀ c ∈ emit entries i v rows, readable files c := by
    unfold emit
    split
    · exact ok
    · simpa only [List.forall_mem_cons] using And.intro hv ok
  induction xs generalizing index p with
  | nil => exact emitOk _ _ _ hp (by simp)
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hr
    rw [gather]
    split
    · rename_i h
      have same : x.file = p.file := (by simpa [extendSpan] using h :
        index < selected ∧ x.file = p.file).2
      have next := ord.1 same
      exact ih _ _ (same_span files p x hp hr.1 same next) hr.2 (span_link p x xs same next ord.2)
    · exact emitOk _ _ _ hp (ih _ _ hr.1 hr.2 ord.2)

theorem spans_readable (files : Files) (entries : Nat) (xs : List Chunk)
    (h : valid files xs) : ∀ c ∈ spans entries xs, readable files c := by
  cases xs with
  | nil => simp [spans]
  | cons p xs =>
    obtain ⟨hr, ord⟩ := h
    rw [List.forall_mem_cons] at hr
    exact gather_readable _ _ _ _ p xs hr.1 hr.2 ord

end Ghost.FrozenRange

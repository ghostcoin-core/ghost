import FrozenSpan

namespace Ghost.FrozenRange

/-- In a Go full slice, the upper and maximum indices determine the
length and capacity relative to the lower index. -/
def viewCapacity (offset size : Nat) : Nat :=
  let (lo, _, high) := rawView offset size
  high - lo

def view (data : Bytes) (offset size : Nat) : Bytes :=
  let (lo, hi, _) := rawView offset size
  (data.drop lo).take (hi - lo)

theorem full_view (data : Bytes) (offset size : Nat) :
    view data offset size = (data.drop offset).take size ∧
    viewCapacity offset size = size := by
  simp [view, viewCapacity, rawView]

/-- Only an append fitting the original capacity can write to its array.
Model the bytes in the original array, irrespective of the returned slice. -/
def appendBacking (data : Bytes) (offset size : Nat) (extra : Bytes) : Bytes :=
  let (_, hi, high) := rawView offset size
  if hi + extra.length ≤ high then
    data.take hi ++ extra ++ data.drop (hi + extra.length)
  else data

theorem append_isolated (data extra : Bytes) (offset size : Nat) :
    appendBacking data offset size extra = data := by
  cases extra with
  | nil => simp [appendBacking, rawView]
  | cons b bs =>
    simp [appendBacking, rawView]
    intro impossible
    omega

theorem next_view (data extra : Bytes) (offset size next : Nat) :
    view (appendBacking data offset size extra) (offset+size) next =
      view data (offset+size) next := by rw [append_isolated]

def separate (data : Bytes) (offset : Nat) : List Nat → List Bytes
  | [] => []
  | n :: ns => view data offset n :: separate data (offset+n) ns

theorem separate_at (data : Bytes) (offset : Nat) (rows : List Chunk)
    (h : data.drop offset = payload rows) :
    separate data offset (rows.map width) = rows.map Chunk.bytes := by
  induction rows generalizing offset with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, separate, List.map_cons, (full_view _ _ _).1]
    have pieces : data.drop offset = x.bytes ++ payload xs := h
    have next : data.drop (offset + width x) = payload xs := by
      rw [← List.drop_drop, pieces]
      exact List.drop_left
    rw [ih _ next, pieces]
    exact congrArg (fun part => part :: xs.map Chunk.bytes) List.take_left

theorem separate_exact (entries : Nat) (rows : List Chunk) :
    separate (payload (spans entries rows)) 0 (rows.map width) = rows.map Chunk.bytes := by
  apply separate_at
  rw [List.drop_zero, span_bytes]

inductive Failure where
  | table
  | closed
  | outside
  | index (code : Nat)
  | missing (file : Nat)
  | read (file start length code : Nat)
  | decode (code : Nat)
  deriving DecidableEq, Repr

inductive Result (α : Type) where
  | ok (value : α)
  | failed (fault : Failure)
  deriving DecidableEq, Repr

variable {α β : Type}

def checked (f : α → Result β) : List α → Result (List β)
  | [] => .ok []
  | x :: xs =>
    match f x with
    | .failed e => .failed e
    | .ok a =>
      match checked f xs with
      | .failed e => .failed e
      | .ok more => .ok (a :: more)

theorem all_checked (f : α → Result β) (want : α → β) (xs : List α)
    (ok : ∀ x ∈ xs, f x = .ok (want x)) :
    checked f xs = .ok (xs.map want) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    simp [checked, ok.1, ih ok.2]

theorem first_failure (f : α → Result β) (before after : List α) (x : α) (fault : Failure)
    (ok : ∀ a ∈ before, ∃ b, f a = .ok b) (stop : f x = .failed fault) :
    checked f (before ++ x :: after) = .failed fault := by
  induction before with
  | nil => simp [checked, stop]
  | cons y ys ih =>
    rw [List.forall_mem_cons] at ok
    obtain ⟨v, read⟩ := ok.1
    simp [checked, read, ih ok.2]

/-- An existing descriptor can still return a read error. Any short read
with an error drops its bytes at the Go return. -/
def fetch (files : Files) (present : Nat → Bool) (ioError : Chunk → Option Nat)
    (s : Chunk) : Result Bytes :=
  if !present s.file then .failed (.missing s.file) else
    match ioError s with
    | some code => .failed (.read s.file s.start (width s) code)
    | none => .ok (((files s.file).drop s.start).take (width s))

def readSpans (read : Chunk → Result Bytes) (entries : Nat) (xs : List Chunk) :
    Result (List Bytes) :=
  match checked read (spans entries xs) with
  | .failed e => .failed e
  | .ok parts => .ok (separate parts.flatten 0 (xs.map width))

theorem first_read_error (read : Chunk → Result Bytes) (entries : Nat)
    (xs before after : List Chunk) (x : Chunk) (fault : Failure)
    (split : spans entries xs = before ++ x :: after)
    (ok : ∀ a ∈ before, ∃ b, read a = .ok b) (stop : read x = .failed fault) :
    readSpans read entries xs = .failed fault := by
  simp [readSpans, split, first_failure read before after x fault ok stop]

theorem complete_read (files : Files) (entries : Nat) (xs : List Chunk)
    (h : valid files xs) :
    readSpans (fetch files (fun _ => true) (fun _ => none)) entries xs =
      .ok (xs.map Chunk.bytes) := by
  have ok : ∀ s ∈ spans entries xs, fetch files (fun _ => true) (fun _ => none) s = .ok s.bytes := by
    intro s hs
    have ready := spans_readable files entries xs h s hs
    unfold readable at ready
    simp [fetch, ready]
  unfold readSpans
  rw [all_checked _ Chunk.bytes _ ok]
  exact congrArg Result.ok (separate_exact entries xs)

end Ghost.FrozenRange

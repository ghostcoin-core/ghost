import FrozenLayout

namespace Ghost.FrozenRange

def max64 : Nat := 18446744073709551615

def clipped (items start count : Nat) : Nat :=
  if clip count items start then items - start else count

/-- Model the former unsigned exclusive-end comparison. -/
def previous (items start count : Nat) : Nat :=
  if (start + count) % (max64 + 1) > items then items - start else count

inductive Gate where
  | unknownTable
  | closed
  | bounds
  | ready (count : Nat)
  deriving DecidableEq, Repr

def gate (existsTable badIndex badHead badMeta : Bool) (items start hidden count : Nat) : Gate :=
  if !existsTable then .unknownTable else
  if closed badIndex badHead badMeta then .closed else
  if outOfBounds items start hidden count then .bounds else
  .ready (clipped items start count)

theorem clipped_min (items start count : Nat) :
    clipped items start count = min count (items - start) := by
  unfold clipped clip
  split <;> simp_all <;> omega

theorem same_when_representable {items start count : Nat} (h : start + count ≤ max64) :
    clipped items start count = previous items start count := by
  rw [clipped_min, previous, Nat.mod_eq_of_lt (by omega : start + count < max64 + 1)]
  split <;> omega

theorem last_at_maximum :
    previous max64 (max64 - 1) 2 = 2 ∧
    clipped max64 (max64 - 1) 2 = 1 ∧
    clipped 10 9 max64 = 1 ∧ previous 10 9 max64 = max64 := by decide

theorem rejected_first (a b c : Bool) (items start hidden count : Nat) :
    gate false a b c items start hidden count = .unknownTable ∧
    (a = true ∨ b = true ∨ c = true →
      gate true a b c items start hidden count = .closed) := by
  cases a <;> cases b <;> cases c <;> simp [gate, closed]

theorem gate_exact (items start hidden count n : Nat) :
    gate true false false false items start hidden count = .ready n ↔
      start < items ∧ hidden ≤ start ∧ 0 < count ∧ n = min count (items - start) := by
  simp [gate, closed, outOfBounds, clipped_min]
  split <;> simp_all <;> omega

theorem positive_in_bounds {items start hidden count n : Nat}
    (h : gate true false false false items start hidden count = .ready n)
    (limit : items ≤ max64) :
    0 < n ∧ n ≤ count ∧ start + n ≤ items ∧ start + n ≤ max64 := by
  rw [gate_exact] at h
  omega

/-- The n records occupy n+1 entries in the physically retained index.
    Each pair has both six-byte entries in the one buffer read. -/
theorem index_bounds {items start hidden count n offset i : Nat}
    (h : gate true false false false items start hidden count = .ready n)
    (hbase : offset ≤ hidden) (hi : i < n) :
    i + 1 < n + 1 ∧
    i * indexBytes + 2 * indexBytes ≤ (n + 1) * indexBytes ∧
    (start - offset) * indexBytes + (n + 1) * indexBytes ≤
      (items - offset + 1) * indexBytes := by
  rw [gate_exact] at h
  unfold indexBytes
  omega

structure Entry where
  file : Nat
  offset : Nat
  deriving DecidableEq, Repr

def appended (load : Nat → Entry) : Nat → List Entry
  | 0 => []
  | n+1 => appended load n ++ [load (n * indexBytes)]

def indexed (load : Nat → Entry) (n : Nat) : List Entry :=
  (List.range n).map (fun i => load (i * indexBytes))

theorem same_entries (load : Nat → Entry) (n : Nat) :
    indexed load n = appended load n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [indexed, appended, List.range_succ, ← ih]

def normalize (relative : Nat) : List Entry → List Entry
  | a :: b :: rest =>
    (if baseEntry relative then ⟨b.file, 0⟩ else a) :: b :: rest
  | xs => xs

theorem same_normalized (load : Nat → Entry) (relative count : Nat) :
    normalize relative (indexed load (count + 1)) =
      normalize relative (appended load (count + 1)) := by
  rw [same_entries]

theorem exact_entries (load : Nat → Entry) (relative count : Nat) :
    (normalize relative (indexed load (count+1))).length = count+1 := by
  have same (xs : List Entry) : (normalize relative xs).length = xs.length := by
    match xs with
    | [] | [_] | _ :: _ :: _ => rfl
  rw [same]
  simp [indexed]

def origin (a b : Entry) : Nat :=
  if crossing a.file b.file then 0 else a.offset

theorem first_after_trim (a b : Entry) (rest : List Entry) :
    normalize 0 (a :: b :: rest) = ⟨b.file, 0⟩ :: b :: rest ∧
    origin ⟨b.file, 0⟩ b = 0 := by simp [normalize, baseEntry, origin]

theorem file_offset (a b : Entry) :
    (a.file = b.file → origin a b = a.offset) ∧
    (a.file ≠ b.file → origin a b = 0) := by
  simp [origin, crossing]
  by_cases h : a.file = b.file <;> simp [h]

end Ghost.FrozenRange

import PagePartition

namespace Ghost.SnapshotPages

-- Assigning each reply to tr.pages[p] using a stable history. The value
-- stored at position i can be reasoned about independently of all others.
def writeSlot {α : Type} (read : Nat → α) (i : Nat) (prev : Option α) (p : Nat) :=
  if i = p then some (read p) else prev

theorem retainedSlot {α : Type} (read : Nat → α) (i : Nat) (ops : List Nat) :
    ops.foldl (writeSlot read i) (some (read i)) = some (read i) := by
  induction ops with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, writeSlot]
    split
    · rename_i eq
      rw [← eq]
      exact ih
    · exact ih

theorem finalSlot {α : Type} (read : Nat → α) (i : Nat) (ops : List Nat) (hit : i ∈ ops) :
    ops.foldl (writeSlot read i) none = some (read i) := by
  induction ops with
  | nil => simp at hit
  | cons p ps ih =>
    rw [List.foldl_cons, writeSlot]
    split
    · rename_i eq
      rw [← eq, retainedSlot]
    · rename_i diff
      exact ih ((List.mem_cons.mp hit).resolve_left diff)

def materialize {α : Type} (n : Nat) (read : Nat → α) (ops : List Nat) :=
  (List.range n).map fun i => ops.foldl (writeSlot read i) none

theorem samePages {α : Type} (n : Nat) (read : Nat → α) :
    materialize n read (visits n) = materialize n read (oldVisits n) := by
  unfold materialize
  apply List.map_congr_left
  intro i hi
  have live := List.mem_range.mp hi
  rw [orderedCover, oldVisits, finalSlot read i _ hi,
      finalSlot read i _ (oldCovers n n 0 i (by omega) (by omega) live)]

theorem readsInRange (n : Nat) (q : Request) (hq : q ∈ calls n) :
    ∀ p ∈ q.indices, q.first ≤ p ∧ p < n := by
  have h := (legalCalls n q hq).2.1
  intro p hp
  obtain ⟨i, hi, eq⟩ := List.mem_range'.mp hp
  omega

def pageCount (count : Nat) := (count + pageLeaves - 1) / pageLeaves

def positions (count page : Nat) := List.range' (page * pageLeaves) (occupied page count)

theorem pageEmpty (count page : Nat) :
    occupied page count = 0 ↔ pageCount count ≤ page := by
  dsimp [occupied, pageCount, pageLeaves]
  split <;> omega

theorem fullPage (count page : Nat) :
    occupied page count = pageLeaves ↔ (page+1) * pageLeaves ≤ count := by
  dsimp [occupied, pageLeaves]
  split <;> omega

theorem finalPartial (count page : Nat)
    (live : 0 < occupied page count) (short : occupied page count < pageLeaves) :
    page + 1 = pageCount count ∧ occupied page count = count % pageLeaves := by
  dsimp [occupied, pageLeaves, pageCount] at *
  by_cases h : page * 4096 ≥ count
  · rw [if_pos h] at live
    omega
  · rw [if_neg h] at live short ⊢
    omega

theorem bufferSize (count page : Nat) :
    (positions count page).length = occupied page count ∧
    occupied page count ≤ pageLeaves := by
  constructor
  · simp [positions]
  · dsimp [occupied, pageLeaves]
    split <;> omega

theorem recordFits (count page pos : Nat) (cap : count ≤ maxNotes)
    (hit : pos ∈ positions count page) : pos < count ∧ pos < 2^32 := by
  obtain ⟨i, hi, eq⟩ := List.mem_range'.mp hit
  dsimp [occupied, pageLeaves] at hi
  unfold pageLeaves at eq
  unfold maxNotes at cap
  split at hi <;> omega

theorem consumedPrefix (count upto : Nat) :
    (List.range upto).flatMap (positions count) =
      List.range' 0 (min count (upto * pageLeaves)) := by
  induction upto with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton]
    unfold positions
    by_cases finish : count ≤ k * pageLeaves
    · have endBound : count ≤ (k+1) * pageLeaves := by unfold pageLeaves at *; omega
      simp [occupied, finish, Nat.min_eq_left finish, Nat.min_eq_left endBound]
    · rw [Nat.min_eq_right (by omega : k * pageLeaves ≤ count)]
      have concat := List.range'_append_1 (s := 0) (m := k * pageLeaves)
        (n := occupied k count)
      rw [Nat.zero_add] at concat
      rw [concat]
      congr 1
      dsimp [occupied, pageLeaves] at *
      split <;> omega

theorem allPositions (count : Nat) :
    (visits (pageCount count)).flatMap (positions count) = List.range count := by
  rw [orderedCover, consumedPrefix, List.range_eq_range']
  congr 1
  unfold pageCount pageLeaves
  omega

#print axioms retainedSlot
#print axioms finalSlot
#print axioms samePages
#print axioms readsInRange
#print axioms pageEmpty
#print axioms fullPage
#print axioms finalPartial
#print axioms bufferSize
#print axioms recordFits
#print axioms consumedPrefix
#print axioms allPositions

end Ghost.SnapshotPages

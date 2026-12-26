import PageLease
import PageEquivalence

namespace Ghost.SnapshotPages

-- A complete range provides an eight-byte height and the expected note
-- at each exact key. Cursor values are copied before advancing.
def FullRange (s : LeafSource) (is : List Nat) (row : Nat → Note) :=
  ∀ i ∈ is, ∃ number : Bytes, number.length = 8 ∧ (row i).valid ∧
    s.disk i = .key (s.stem.length+4) s.stem i (.found (stored number (row i)))

theorem orderedRange (s : LeafSource) (is : List Nat) (row : Nat → Note)
    (ok : FullRange s is row) :
    walk s true is = ⟨is.map LeafAction.advance ++ [.release], .ok (is.map row)⟩ := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨number,width,valid,hit⟩ := ok i (by simp)
    have tail := ih (fun j h => ok j (by simp [h]))
    rw [walk]
    simp [exactKey _ _ _ hit, decodeValidLeaf i number (row i) width valid, tail, prependNote]

-- A successful prefix does not change the first error or the point
-- reader's treatment of the still-unread suffix.
def afterNotes (notes : List Note) : Except LeafError (List Note) → Except LeafError (List Note)
  | .ok rest => .ok (notes ++ rest)
  | .error e => .error e

theorem successfulPrefix (s : LeafSource) (pre post : List Nat) (row : Nat → Note)
    (ok : FullRange s pre row) :
    walk s true (pre ++ post) =
      ⟨pre.map LeafAction.advance ++ (walk s true post).actions,
       afterNotes (pre.map row) (walk s true post).result⟩ := by
  induction pre with
  | nil =>
    simp only [List.nil_append, List.map_nil]
    generalize walk s true post = x
    cases x with
    | mk events result => cases result <;> rfl
  | cons j js ih =>
    obtain ⟨number,width,valid,hit⟩ := ok j (by simp)
    have tail := ih (fun k h => ok k (by simp [h]))
    rw [List.cons_append,walk]
    simp [exactKey _ _ _ hit,decodeValidLeaf j number (row j) width valid,tail]
    cases (walk s true post).result <;> rfl

theorem gapAfterPrefix (s : LeafSource) (pre post : List Nat) (row : Nat → Note)
    (ok : FullRange s pre row) (i : Nat) (absent : nextWord s i = .absent) :
    walk s true (pre ++ i::post) =
      ⟨pre.map LeafAction.advance ++ [.advance i,.release] ++ (walk s false (i::post)).actions,
       afterNotes (pre.map row) (pointRead s (i::post))⟩ := by
  rw [successfulPrefix _ _ _ _ ok, fallbackRead _ _ _ absent]
  simp [onlyPointReads]

theorem stopAfterPrefix (s : LeafSource) (pre post : List Nat) (row : Nat → Note)
    (ok : FullRange s pre row) (i : Nat) (e : LeafError)
    (failed : decodeLeaf i (fetch s true i).word = .error e) :
    walk s true (pre ++ i::post) =
      ⟨pre.map LeafAction.advance ++ (fetch s true i).actions ++ finishRead (fetch s true i).active,
       .error e⟩ := by
  rw [successfulPrefix _ _ _ _ ok, failedAtFront _ _ _ _ _ failed]
  simp [afterNotes]

theorem orderedDiskPage (s : LeafSource) (count p : Nat) (row : Nat → Note)
    (large : 8 ≤ occupied p count) (ok : FullRange s (positions count p) row) :
    rangeRead s true none (positions count p) =
      ⟨(positions count p).map LeafAction.advance ++ [.release],
        .ok ((positions count p).map row)⟩ := by
  have enough : 8 ≤ (positions count p).length := by rw [(bufferSize count p).1]; exact large
  simp [rangeRead,scanRoute,enough,orderedRange _ _ row ok]

theorem boundedScan (s : LeafSource) (count p : Nat) (row : Nat → Note)
    (large : 8 ≤ occupied p count) (ok : FullRange s (positions count p) row) :
    (rangeRead s true none (positions count p)).actions.length = occupied p count + 1 ∧
    (rangeRead s true none (positions count p)).actions.length ≤ 4097 := by
  have size := bufferSize count p
  unfold pageLeaves at size
  rw [orderedDiskPage _ _ _ row large ok]
  simp [size.1]
  omega

theorem rangeEquivalent (s : LeafSource) (disk : Bool) (is : List Nat)
    (ok : Consistent s is) :
    (rangeRead s disk none is).result = pointRead s is := by
  unfold rangeRead
  split
  · exact sameLeafReads _ _ _ ok
  · exact onlyPointReads _ _

-- This includes arbitrary root checks and the marker-only projection.
-- Both run after readLeaves has returned, using just the observed records.
theorem samePageObservation {α : Type} (s : LeafSource) (disk : Bool) (count p : Nat)
    (observe : Except LeafError (List Note) → α) (ok : Consistent s (positions count p)) :
    observe (rangeRead s disk none (positions count p)).result =
      observe (pointRead s (positions count p)) := by rw [rangeEquivalent _ _ _ ok]

def Present (s : LeafSource) (row : Nat → Note) (i : Nat) :=
  ∃ number : Bytes, number.length = 8 ∧ (row i).valid ∧
    s.point i = .found (stored number (row i))

theorem pointValues (s : LeafSource) (is : List Nat) (row : Nat → Note)
    (ok : ∀ i ∈ is, Present s row i) : pointRead s is = .ok (is.map row) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨number,width,valid,hit⟩ := ok i (by simp)
    have tail := ih (fun j h => ok j (by simp [h]))
    simp [pointRead,hit,decodeValidLeaf _ _ _ width valid,tail,prependNote]

def pageGroup (s : LeafSource) (disk : Bool) (count : Nat) :
    List Nat → Except LeafError (List (List Note))
  | [] => .ok []
  | p::ps =>
    match (rangeRead s disk none (positions count p)).result with
    | .error e => .error e
    | .ok notes =>
      match pageGroup s disk count ps with
      | .error e => .error e
      | .ok rows => .ok (notes::rows)

def StableLeaves (s : LeafSource) (count : Nat) (row : Nat → Note) :=
  ∀ i, i < count → Present s row i ∧ (nextWord s i ≠ .absent → nextWord s i = s.point i)

theorem samePageGroup (s : LeafSource) (disk : Bool) (count : Nat) (ps : List Nat)
    (row : Nat → Note) (cap : count ≤ maxNotes) (ok : StableLeaves s count row) :
    pageGroup s disk count ps = .ok (ps.map (fun p => (positions count p).map row)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have live := fun i h => ok i (recordFits count p i cap h).1
    have consistent : Consistent s (positions count p) := fun i h => (live i h).2
    have rows := pointValues s (positions count p) row (fun i h => (live i h).1)
    rw [pageGroup,rangeEquivalent _ _ _ consistent,rows]
    simp [ih]

def expectedPages (count : Nat) (row : Nat → Note) :=
  (List.range (pageCount count)).map (fun p => (positions count p).map row)

theorem readAllPages (s : LeafSource) (disk : Bool) (count : Nat) (row : Nat → Note)
    (cap : count ≤ maxNotes) (ok : StableLeaves s count row) :
    pageGroup s disk count (visits (pageCount count)) = .ok (expectedPages count row) := by
  rw [samePageGroup _ _ _ _ row cap ok, orderedCover]
  rfl

-- The existing builder consumes checked pages. Here the caller supplies
-- the same accepted canonical view and root decisions for these pages.
def readSnapshot (s : LeafSource) (disk : Bool) (count : Nat) (t : Tree)
    (lower : Nat → Siblings) (upper : Siblings) (withLeaf : Bool) : Except HintError Records :=
  match pageGroup s disk count (visits (pageCount count)) with
  | .error _ => .error .history
  | .ok pages => current {t with pages := pages} lower upper withLeaf

theorem orderedSnapshot (s : LeafSource) (disk : Bool) (count : Nat) (row : Nat → Note)
    (t : Tree) (valid : t.valid) (pages : t.pages = expectedPages count row)
    (cap : count ≤ maxNotes) (ok : StableLeaves s count row)
    (lower : Nat → Siblings) (upper : Siblings) (withLeaf : Bool) :
    readSnapshot s disk count t lower upper withLeaf = .ok (previous t lower upper withLeaf) := by
  unfold readSnapshot
  rw [readAllPages _ _ _ row cap ok, ←pages]
  exact snapshotEquivalent t valid lower upper withLeaf

#print axioms successfulPrefix
#print axioms gapAfterPrefix
#print axioms stopAfterPrefix
#print axioms orderedRange
#print axioms orderedDiskPage
#print axioms boundedScan
#print axioms rangeEquivalent
#print axioms samePageObservation
#print axioms pointValues
#print axioms samePageGroup
#print axioms readAllPages
#print axioms orderedSnapshot

end Ghost.SnapshotPages

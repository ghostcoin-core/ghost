import TailLease

namespace Ghost.TailRead
open Ghost.SnapshotPages Ghost.HistoryFrame

-- Frontier and completed page bytes are opaque. No equation about the
-- hash function or the store is used to move pure frontier work.
structure Context where
  capacity : Nat
  number : Nat
  disk : Bool
  source : Nat → Nat → LeafSource
  acquisition : Slot → Option Nat
  append : Nat → Nat → Bytes → Bytes → Bytes × Bytes
  pageRoot : Nat → Nat → Nat → Answer (Option Bytes)

-- One kind's local cursor plus entries of the current block. A rollover
-- resets the frontier and count, retaining entries already emitted.
structure View where
  index : Nat
  count : Nat
  frontier : Bytes
  entries : List Entry
  deriving DecidableEq

def checkSlot (s : Slot) (v : View) : Answer View :=
  if outOfOrder s v.index v.count then .error (.order s.kind v.index v.count)
  else .ok v

def prepare (capacity : Nat) (s : Slot) (v : View) : Answer View :=
  if !known s.kind then .error (.invalid s.kind)
  else if v.count = capacity then
    if badRollover s.kind v.index v.entries.length then .error (.rollover s.kind)
    else checkSlot s ⟨v.index+1,0,[],v.entries⟩
  else checkSlot s v

theorem prepared (capacity : Nat) (s : Slot) (before v : View)
    (ok : prepare capacity s before = .ok v) :
    known s.kind = true ∧ s.tree = v.index ∧ s.position = v.count := by
  unfold prepare checkSlot at ok
  split at ok
  · contradiction
  · next valid =>
    have good : known s.kind = true := by simpa using valid
    split at ok
    · split at ok
      · contradiction
      · split at ok
        · contradiction
        · next exactSlot =>
          cases ok
          exact ⟨good,by simpa [outOfOrder] using exactSlot⟩
    · split at ok
      · contradiction
      · next exactSlot =>
        cases ok
        exact ⟨good,by simpa [outOfOrder] using exactSlot⟩

theorem noTreeRollover (cap : Nat) (s : Slot) (v : View)
    (tree : isTree s.kind = true) (full : v.count = cap) (out : v.entries ≠ []) :
    prepare cap s v = .error (.rollover s.kind) := by
  have pos : 0 < v.entries.length := List.length_pos_iff.mpr out
  simp [prepare,known,full,badRollover,tree,pos]

theorem noIndexWrap (cap : Nat) (s : Slot) (v : View)
    (valid : known s.kind = true) (full : v.count = cap) (last : v.index = lastTree) :
    prepare cap s v = .error (.rollover s.kind) := by
  simp [prepare,valid,full,badRollover,last]

theorem markerRollover (cap : Nat) (k : Nat) (v : View)
    (list : marker k = true) (full : v.count = cap) (room : v.index < lastTree) :
    prepare cap ⟨k,v.index+1,0⟩ v = .ok ⟨v.index+1,0,[],v.entries⟩ := by
  have notTree : isTree k = false := by
    simp only [isTree,marker,decide_eq_true_eq,decide_eq_false_iff_not] at *
    omega
  simp [prepare,known,list,full,badRollover,Nat.ne_of_lt room,notTree,checkSlot,outOfOrder]

def compareRoot (c : Context) (k index page : Nat) (root : Bytes) (next : View) : Answer View :=
  match c.pageRoot k index page with
  | .error err => .error err
  | .ok none => .ok next
  | .ok (some found) =>
    if root ≠ found then .error (.page k index page) else .ok next

def move (c : Context) (k : Nat) (v : View) (e : Entry) : Answer View :=
  let next := { v with count := v.count+1, entries := v.entries ++ [e] }
  if marker k then .ok next
  else
    let roots := c.append k v.count v.frontier e.leaf
    let after := { next with frontier := roots.1 }
    if checksPage after.count then
      compareRoot c k v.index (pageOf e.position) roots.2 after
    else .ok after

theorem pageMismatch (c : Context) (k index page : Nat) (root found : Bytes) (next : View)
    (present : c.pageRoot k index page = .ok (some found)) (different : root ≠ found) :
    compareRoot c k index page root next = .error (.page k index page) := by
  simp [compareRoot,present,different]

theorem noStoredPage (c : Context) (k index page : Nat) (root : Bytes) (next : View)
    (absent : c.pageRoot k index page = .ok none) :
    compareRoot c k index page root next = .ok next := by
  simp [compareRoot,absent]

theorem notBoundary (c : Context) (k : Nat) (v : View) (e : Entry)
    (early : checksPage (v.count+1) = false) :
    ∃ w, move c k v e = .ok w ∧ w.index = v.index ∧ w.count = v.count+1 := by
  unfold move
  dsimp only
  split
  · exact ⟨_,rfl,rfl,rfl⟩
  · simp only [early,Bool.false_eq_true,if_false]
    exact ⟨_,rfl,rfl,rfl⟩

-- Every internal position is before any page check. The capacity is
-- page-aligned, so it cannot call for another rollover either.
theorem nextPrepared (c : Context) (first : Slot) (rest : List Slot) (j : Nat)
    (v ready : View) (e : Entry) (aligned : c.capacity % pageWidth = 0)
    (later : j+1 < runSize first rest)
    (ok : prepare c.capacity (consecutive first j) v = .ok ready) :
    ∃ next, move c first.kind ready e = .ok next ∧
      prepare c.capacity (consecutive first (j+1)) next = .ok next := by
  obtain ⟨good,idx,pos⟩ := prepared _ _ _ _ ok
  simp only [consecutive] at good idx pos
  have early := noEarlyBoundary first rest j later
  obtain ⟨next,eq,a,b⟩ := notBoundary c first.kind ready e (by rw [← pos]; exact early)
  have count : next.count = first.position+(j+1) := by omega
  have room : next.count ≠ c.capacity := by
    intro full
    have vcap : first.position+j+1 = c.capacity := by omega
    simp [checksPage,vcap,aligned] at early
  exact ⟨next,eq,by simp [prepare,consecutive,good,room,checkSlot,outOfOrder,idx,a,← count]⟩

#print axioms prepared
#print axioms noTreeRollover
#print axioms noIndexWrap
#print axioms markerRollover
#print axioms pageMismatch
#print axioms noStoredPage
#print axioms notBoundary
#print axioms nextPrepared

end Ghost.TailRead

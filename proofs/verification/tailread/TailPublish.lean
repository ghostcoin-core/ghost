import TailBlock

namespace Ghost.TailRead
open Ghost.SnapshotPages Ghost.HistoryFrame

-- A successful canonicalHeader observation supplies Context.number and
-- the header fields. The header hash, expected roots and root calculation
-- are observations, not an implementation of the underlying primitives.
structure Anchor where
  requested : Bytes
  observed : Bytes
  parent : Bytes
  failure : Option Nat
  applied : Store
  expected : Nat → Option Bytes
  restoreRoot : Nat → Nat → Bytes → Bytes

structure EndState where
  index : Nat
  count : Nat
  frontier : Bytes

structure Cursor where
  ends : Nat → EndState
  parent : Bytes
  number : Nat

def beginBlock (t : Cursor) : Working :=
  fun k => ⟨(t.ends k).index,(t.ends k).count,(t.ends k).frontier,[]⟩

def beyond (cap k : Nat) (v : View) : Option Slot :=
  if v.count = cap then
    if v.index = lastTree then none else some ⟨k,v.index+1,0⟩
  else some ⟨k,v.index,v.count⟩

def checkLast (c : Context) (k : Nat) (v : View) : Option Problem :=
  match beyond c.capacity k v with
  | none => none
  | some s =>
    match (c.source k s.tree).point s.position with
    | .absent => none
    | .failed code => some (.io code)
    | .found raw =>
      match storedValue raw with
      | none => some (.width raw.length)
      | some (height,_) =>
        if Ghost.Range.read (height.map UInt8.toNat) ≤ c.number then some (.omitted s) else none

def checks (c : Context) (a : Anchor) (w : Working) : List Nat → Option Problem
  | [] => none
  | k::ks =>
    let v := w k
    match checkLast c k v with
    | some err => some err
    | none =>
      if isTree k && a.expected k != some (a.restoreRoot k v.count v.frontier) then
        some (.rootMismatch k v.index)
      else checks c a w ks

inductive Refusal where
  | canonical (code : Nat)
  | parent (number : Nat)
  | coverage (cause : Ghost.HistoryFrame.Failure)
  | record (cause : Problem)
  deriving DecidableEq

structure Publication where
  cursor : Cursor
  entries : Nat → List Entry
  failure : Option Refusal

def stop (t : Cursor) (cause : Refusal) : Publication := ⟨t,fun _ => [],some cause⟩

def finish (c : Context) (a : Anchor) (t : Cursor) : Answer Working → Publication
  | .error err => stop t (.record err)
  | .ok w =>
    match checks c a w [0,1,2,3] with
    | some err => stop t (.record err)
    | none =>
      let ends := fun k => EndState.mk (w k).index (w k).count (w k).frontier
      ⟨⟨ends,a.requested,c.number⟩,fun k => (w k).entries,none⟩

abbrev Coverage := Store → Nat → Report Slots
abbrev Processing := Context → Working → List Slot → Answer Working

def extendsBlock (c : Context) (a : Anchor) (t : Cursor) :=
  decide (c.number ≠ 0 ∧ c.number-1 = t.number ∧ a.parent = t.parent ∧ a.observed = a.requested)

def nextBlock (coverage : Coverage) (process : Processing)
    (c : Context) (a : Anchor) (t : Cursor) : Publication :=
  match a.failure with
  | some err => stop t (.canonical err)
  | none =>
    if !extendsBlock c a t then stop t (.parent c.number)
    else
      match (coverage a.applied c.number).result with
      | .error err => stop t (.coverage err)
      | .ok slots => finish c a t (process c (beginBlock t) (slots.getD []))

theorem directChild (c : Context) (a : Anchor) (t : Cursor) :
    extendsBlock c a t = true ↔
      c.number = t.number+1 ∧ a.parent = t.parent ∧ a.observed = a.requested := by
  simp only [extendsBlock,decide_eq_true_eq]
  constructor
  · rintro ⟨nonzero,prev,parent,link⟩
    exact ⟨by omega,parent,link⟩
  · rintro ⟨number,parent,link⟩
    exact ⟨by omega,by omega,parent,link⟩

theorem lastIndex (c : Context) (k : Nat) (v : View) (full : v.count = c.capacity)
    (last : v.index = lastTree) : checkLast c k v = none := by
  simp [checkLast,beyond,full,last]

theorem nextIndex (cap k : Nat) (v : View) (full : v.count = cap) (lt : v.index < lastTree) :
    beyond cap k v = some ⟨k,v.index+1,0⟩ := by
  simp [beyond,full,Nat.ne_of_lt lt]

theorem omittedFirst (c : Context) (a : Anchor) (w : Working) (k : Nat) (ks : List Nat)
    (s : Slot) (raw height : Bytes) (note : Note)
    (position : beyond c.capacity k (w k) = some s)
    (found : (c.source k s.tree).point s.position = .found raw)
    (valid : storedValue raw = some (height,note))
    (early : Ghost.Range.read (height.map UInt8.toNat) ≤ c.number) :
    checks c a w (k::ks) = some (.omitted s) := by
  rw [checks]
  simp [checkLast,position,found,valid,early]

theorem rootRequired (c : Context) (a : Anchor) (w : Working) (k : Nat) (ks : List Nat)
    (tree : isTree k = true) (last : checkLast c k (w k) = none)
    (bad : a.expected k ≠ some (a.restoreRoot k (w k).count (w k).frontier)) :
    checks c a w (k::ks) = some (.rootMismatch k (w k).index) := by
  rw [checks]
  simp [last,tree,bad]

theorem atomicFinish (c : Context) (a : Anchor) (t : Cursor)
    (result : Answer Working) (cause : Refusal)
    (failed : (finish c a t result).failure = some cause) :
    finish c a t result = stop t cause := by
  cases result with
  | error err =>
    simp [finish,stop] at failed
    rw [← failed]; rfl
  | ok w =>
    cases h : checks c a w [0,1,2,3] with
    | none => simp [finish,h] at failed
    | some err =>
      simp [finish,h,stop] at failed
      simp [finish,h,← failed]

theorem atomicFailure (c : Context) (a : Anchor) (t : Cursor) (cause : Refusal)
    (failed : (nextBlock coveredSlots grouped c a t).failure = some cause) :
    nextBlock coveredSlots grouped c a t = stop t cause := by
  unfold nextBlock at failed ⊢
  split
  · next h => simp [h,stop] at failed; rw [← failed]
  · next h =>
    simp only [h] at failed
    split
    · next miss => simp [miss,stop] at failed; rw [← failed]
    · next hit =>
      simp only [hit] at failed
      split
      · next h => simp [h,stop] at failed; rw [← failed]
      · next h => simp only [h] at failed; exact atomicFinish _ _ _ _ _ failed

theorem published (c : Context) (a : Anchor) (t : Cursor) (w : Working)
    (ok : checks c a w [0,1,2,3] = none) :
    (finish c a t (.ok w)).cursor.parent = a.requested ∧
    (finish c a t (.ok w)).cursor.number = c.number ∧
    (finish c a t (.ok w)).failure = none ∧
    ∀ k, (finish c a t (.ok w)).entries k = (w k).entries ∧
      (finish c a t (.ok w)).cursor.ends k = ⟨(w k).index,(w k).count,(w k).frontier⟩ := by
  simp [finish,ok]

theorem samePublication (c : Context) (a : Anchor) (t : Cursor)
    (aligned : c.capacity % pageWidth = 0)
    (stable : ∀ slots, (coveredSlots a.applied c.number).result = .ok slots →
      Stable c (slots.getD [])) :
    nextBlock coveredSlots grouped c a t = nextBlock previousSlots original c a t := by
  unfold nextBlock
  rw [← sameSlotReport]
  cases h : (coveredSlots a.applied c.number).result with
  | error err => rfl
  | ok slots => simp only [sameBlock c (beginBlock t) _ aligned (stable slots h)]

theorem fromFrame (c : Context) (a : Anchor) (t : Cursor)
    (tip : Nat) (hash : Ghost.Range.Bytes) (slots : List Slot)
    (fits : tip < 256^8) (live : c.number ≤ tip) (width : hash.length = 32) (valid : Valid slots)
    (applied : a.applied = ⟨.value (Ghost.Range.be 8 tip ++ hash),hash,.value (encode c.number slots)⟩)
    (canonical : a.failure = none) (child : extendsBlock c a t = true)
    (aligned : c.capacity % pageWidth = 0) (stable : Stable c slots) :
    nextBlock coveredSlots grouped c a t = finish c a t (original c (beginBlock t) slots) := by
  have same := (writtenCoverage tip c.number hash slots fits live width valid).2
  have decoded : (nilOrSlots slots).getD [] = slots := by cases slots <;> simp [nilOrSlots]
  simp only [nextBlock,canonical,child,applied,same,decoded,Bool.not_true,Bool.false_eq_true,if_false]
  rw [sameBlock c _ slots aligned stable]

#print axioms directChild
#print axioms lastIndex
#print axioms nextIndex
#print axioms omittedFirst
#print axioms rootRequired
#print axioms atomicFinish
#print axioms atomicFailure
#print axioms published
#print axioms samePublication
#print axioms fromFrame

end Ghost.TailRead

import TailRuns

namespace Ghost.TailRead
open Ghost.SnapshotPages Ghost.HistoryFrame

-- Preserve the offending slot and the block heights. Page and end checks
-- can return any error supplied by the corresponding observation.
inductive Problem where
  | io (code : Nat)
  | missing (s : Slot)
  | width (size : Nat)
  | height (s : Slot) (got want : Nat)
  | invalid (k : Nat)
  | rollover (k : Nat)
  | order (k index count : Nat)
  | page (k index page : Nat)
  | omitted (s : Slot)
  | rootMismatch (k index : Nat)
  deriving DecidableEq

inductive Answer (α : Type) where
  | ok (value : α)
  | error (cause : Problem)
  deriving DecidableEq

def checkedEntry (number : Nat) (s : Slot) : LeafWord → Answer Entry
  | .absent => .error (.missing s)
  | .failed code => .error (.io code)
  | .found raw =>
    match storedValue raw with
    | none => .error (.width raw.length)
    | some (height,n) =>
      let actual := Ghost.Range.read (height.map UInt8.toNat)
      if otherHeight actual number then .error (.height s actual number)
      else .ok (entry s n)

def numberBytes (number : Nat) : Bytes := (Ghost.Range.be 8 number).map UInt8.ofNat

theorem storedEntry (s : Slot) (actual number : Nat) (note : Note)
    (fit : actual < 256^8) (valid : note.valid) :
    checkedEntry number s (.found (stored (numberBytes actual) note)) =
      if actual = number then .ok (entry s note) else .error (.height s actual number) := by
  have len : (numberBytes actual).length = 8 := by simp [numberBytes,Ghost.Range.sizeOfBE]
  have back : (numberBytes actual).map UInt8.toNat = Ghost.Range.be 8 actual := by
    unfold numberBytes
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro n mem
    exact Nat.mod_eq_of_lt (Ghost.Range.bytesOnly 8 actual n mem)
  rw [checkedEntry,storedRoundTrip _ _ len valid]
  simp only [back,Ghost.Range.readBE fit]
  by_cases eq : actual = number <;>
    simp [otherHeight,eq]

theorem sameFields (s : Slot) (n : Note) (valid : n.valid) :
    entry s n = ⟨s.tree,s.position,n.leaf,copiedTag (packed n)⟩ := by
  rw [noteTag n valid]
  rfl

def addEntry (e : Entry) : Answer (List Entry) → Answer (List Entry)
  | .error err => .error err
  | .ok es => .ok (e::es)

def originalRead (source : LeafSource) (n : Nat) : List Slot → Answer (List Entry)
  | [] => .ok []
  | s::ss =>
    match checkedEntry n s (source.point s.position) with
    | .error err => .error err
    | .ok e => addEntry e (originalRead source n ss)

structure Trace where
  actions : List LeafAction
  result : Answer (List Entry)
  deriving DecidableEq

-- The range is for one kind and index. On a gap, fetch releases and
-- retries this position, then reports that no iterator is active.
def readLoop (source : LeafSource) (n : Nat) (active : Bool) : List Slot → Trace
  | [] => ⟨finishRead active,.ok []⟩
  | s::ss =>
    let f := fetch source active s.position
    match checkedEntry n s f.word with
    | .error err => ⟨f.actions ++ finishRead f.active,.error err⟩
    | .ok e =>
      let rest := readLoop source n f.active ss
      ⟨f.actions ++ rest.actions,addEntry e rest.result⟩

def readRun (source : LeafSource) (n : Nat) (disk : Bool) (failed : Option Nat)
    (ss : List Slot) : Trace :=
  if useScan ss.length disk then
    match failed with
    | some code => ⟨[],.error (.io code)⟩
    | none => readLoop source n true ss
  else readLoop source n false ss

theorem pointLoop (source : LeafSource) (n : Nat) (ss : List Slot) :
    (readLoop source n false ss).result = originalRead source n ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [readLoop,originalRead]
    cases h : checkedEntry n s (source.point s.position) <;> simp [fetch,h,ih]

theorem sameLoop (source : LeafSource) (n : Nat) (active : Bool) (ss : List Slot)
    (ok : Consistent source (ss.map Slot.position)) :
    (readLoop source n active ss).result = originalRead source n ss := by
  induction ss generalizing active with
  | nil => rfl
  | cons s ss ih =>
    have hd := sameFetch source active s.position (ok s.position (by simp))
    have tl : Consistent source (ss.map Slot.position) := fun i h => ok i (by simp [h])
    rw [readLoop,originalRead]
    simp only [hd]
    cases h : checkedEntry n s (source.point s.position) <;> simp [ih _ tl]

theorem shortRun (source : LeafSource) (n : Nat) (disk : Bool) (failed : Option Nat)
    (ss : List Slot) (short : ss.length < 8 ∨ disk = false) :
    readRun source n disk failed ss = readLoop source n false ss := by
  rcases short with small | wrapped
  · simp [readRun,route,Nat.not_le_of_lt small]
  · simp [readRun,route,wrapped]

theorem sameRead (source : LeafSource) (n : Nat) (disk : Bool) (failed : Option Nat)
    (ss : List Slot) (ok : useScan ss.length disk = true →
      failed = none ∧ Consistent source (ss.map Slot.position)) :
    (readRun source n disk failed ss).result = originalRead source n ss := by
  unfold readRun
  split
  · next scan => simpa [(ok scan).1] using sameLoop source n true ss (ok scan).2
  · exact pointLoop _ _ _

theorem refused (source : LeafSource) (n code : Nat) (ss : List Slot) (long : 8 ≤ ss.length) :
    readRun source n true (some code) ss = ⟨[],.error (.io code)⟩ := by
  simp [readRun,route,long]

theorem fallback (source : LeafSource) (n : Nat) (s : Slot) (ss : List Slot)
    (gap : nextWord source s.position = .absent) :
    readLoop source n true (s::ss) =
      ⟨[.advance s.position,.release] ++ (readLoop source n false (s::ss)).actions,
        (readLoop source n false (s::ss)).result⟩ := by
  rw [readLoop,readLoop]
  cases h : checkedEntry n s (source.point s.position) <;> simp [fetch,gap,h,finishRead]

theorem scanFailure (source : LeafSource) (n code : Nat) (s : Slot) (ss : List Slot)
    (failure : nextWord source s.position = .failed code) :
    readLoop source n true (s::ss) =
      ⟨[.advance s.position,.release],.error (.io code)⟩ := by
  rw [readLoop]
  simp [fetch,failure,checkedEntry,finishRead]

theorem failedEntry (source : LeafSource) (n : Nat) (active : Bool)
    (s : Slot) (ss : List Slot) (err : Problem)
    (failure : checkedEntry n s (fetch source active s.position).word = .error err) :
    readLoop source n active (s::ss) =
      ⟨(fetch source active s.position).actions ++ finishRead (fetch source active s.position).active,
        .error err⟩ := by
  rw [readLoop]
  simp [failure]

#print axioms storedEntry
#print axioms sameFields
#print axioms pointLoop
#print axioms sameLoop
#print axioms shortRun
#print axioms sameRead
#print axioms refused
#print axioms fallback
#print axioms scanFailure
#print axioms failedEntry

end Ghost.TailRead

import TailStep

namespace Ghost.TailRead
open Ghost.SnapshotPages Ghost.HistoryFrame

def moveAll (c : Context) (k : Nat) (v : View) : List Entry → Answer View
  | [] => .ok v
  | e::es =>
    match move c k v e with
    | .error err => .error err
    | .ok next => moveAll c k next es

def finishEntries (c : Context) (k : Nat) (ready : View) : Answer (List Entry) → Answer View
  | .error err => .error err
  | .ok es => moveAll c k ready es

-- The marker branch increments the count by the size of the run once.
def finishGroup (c : Context) (k size : Nat) (ready : View) : Answer (List Entry) → Answer View
  | .error err => .error err
  | .ok es =>
    if marker k then .ok { ready with count := ready.count+size, entries := ready.entries ++ es }
    else moveAll c k ready es

theorem collapsedMarkers (c : Context) (k : Nat) (v : View) (es : List Entry)
    (list : marker k = true) :
    moveAll c k v es = .ok {v with count := v.count + es.length, entries := v.entries ++ es} := by
  induction es generalizing v with
  | nil => simp [moveAll]
  | cons e es ih =>
    simp [moveAll,move,list,ih,Nat.add_assoc,Nat.add_comm 1]

theorem exactCount (source : LeafSource) (n : Nat) (ss : List Slot) (es : List Entry)
    (ok : originalRead source n ss = .ok es) : es.length = ss.length := by
  induction ss generalizing es with
  | nil => cases ok; rfl
  | cons s ss ih =>
    rw [originalRead] at ok
    split at ok
    · contradiction
    · cases tl : originalRead source n ss with
      | error e => simp [tl,addEntry] at ok
      | ok rest =>
        simp only [tl,addEntry,Answer.ok.injEq] at ok
        rw [← ok,List.length_cons,ih _ tl,List.length_cons]

theorem singleMarkerStep (c : Context) (k : Nat) (ready : View) (source : LeafSource)
    (ss : List Slot) :
    finishGroup c k ss.length ready (originalRead source c.number ss) =
    finishEntries c k ready (originalRead source c.number ss) := by
  cases h : originalRead source c.number ss with
  | error e => rfl
  | ok es =>
    rw [finishGroup,finishEntries]
    split
    · next list => rw [collapsedMarkers c k ready es list,exactCount _ _ _ _ h]
    · rfl

-- Reference order before grouping: validate the next position, retrieve
-- its value, check its height, advance and compare any page root, repeat.
def singleKind (c : Context) (v : View) : List Slot → Answer View
  | [] => .ok v
  | s::ss =>
    match prepare c.capacity s v with
    | .error err => .error err
    | .ok ready =>
      match checkedEntry c.number s ((c.source s.kind s.tree).point s.position) with
      | .error err => .error err
      | .ok e =>
        match move c s.kind ready e with
        | .error err => .error err
        | .ok next => singleKind c next ss

theorem replayStep (c : Context) (k : Nat) (ready next : View) (e : Entry)
    (tail : Answer (List Entry)) (ok : move c k ready e = .ok next) :
    finishEntries c k ready (addEntry e tail) = finishEntries c k next tail := by
  cases tail <;> simp [addEntry,finishEntries,moveAll,ok]

-- Delaying frontier work through the end of a run is safe because each
-- nonfinal step is infallible and the next position check must succeed.
theorem replaySeries (c : Context) (s : Slot) (ss : List Slot)
    (j n : Nat) (v ready : View) (aligned : c.capacity % pageWidth = 0)
    (within : j + (n+1) ≤ runSize s ss)
    (ok : prepare c.capacity (consecutive s j) v = .ok ready) :
    singleKind c v (series s j (n+1)) =
      finishEntries c s.kind ready (originalRead (c.source s.kind s.tree) c.number (series s j (n+1))) := by
  induction n generalizing j v ready with
  | zero =>
    rw [series,singleKind,ok,originalRead]
    cases h : checkedEntry c.number (consecutive s j)
        ((c.source s.kind s.tree).point (consecutive s j).position) with
    | error err => simp [consecutive] at h; simp [consecutive,h,finishEntries]
    | ok e =>
      simp only [consecutive] at h ⊢
      cases hm : move c s.kind ready e <;>
        simp [h,hm,series,originalRead,addEntry,finishEntries,moveAll,singleKind]
  | succ n ih =>
    rw [series,singleKind,ok,originalRead]
    cases h : checkedEntry c.number (consecutive s j)
        ((c.source s.kind s.tree).point (consecutive s j).position) with
    | error err => simp [consecutive] at h; simp [consecutive,h,finishEntries]
    | ok e =>
      obtain ⟨next,good,go⟩ := nextPrepared c s ss j v ready e aligned (by omega) ok
      have tail := ih (j+1) next next (by omega) go
      simp only [consecutive] at h ⊢
      simp only [h,good,tail,replayStep c s.kind ready next e _ good]

def group (c : Context) (v : View) (s : Slot) (ss : List Slot) : Answer View :=
  match prepare c.capacity s v with
  | .error err => .error err
  | .ok ready =>
    let size := runSize s ss
    let slots := (s::ss).take size
    let read := readRun (c.source s.kind s.tree) c.number c.disk (c.acquisition s) slots
    finishGroup c s.kind size ready read.result

def Agrees (c : Context) (s : Slot) (ss : List Slot) :=
  useScan (runSize s ss) c.disk = true →
    c.acquisition s = none ∧
    Consistent (c.source s.kind s.tree) (((s::ss).take (runSize s ss)).map Slot.position)

theorem sameGroup (c : Context) (v : View) (s : Slot) (ss : List Slot)
    (aligned : c.capacity % pageWidth = 0) (ok : Agrees c s ss) :
    group c v s ss = singleKind c v ((s::ss).take (runSize s ss)) := by
  have len : ((s::ss).take (runSize s ss)).length = runSize s ss := by
    rw [runPrefix,seriesLength]
  have reads := sameRead (c.source s.kind s.tree) c.number c.disk (c.acquisition s)
    ((s::ss).take (runSize s ss)) (by rw [len]; exact ok)
  unfold group
  cases h : prepare c.capacity s v with
  | error e =>
    rw [runPrefix,runSize,series,singleKind]
    change Answer.error e = _
    rw [show consecutive s 0 = s by rfl,h]
  | ok ready =>
    have finish := singleMarkerStep c s.kind ready (c.source s.kind s.tree)
      ((s::ss).take (runSize s ss))
    rw [len] at finish
    simp only [reads,finish]
    rw [runPrefix]
    exact (replaySeries c s ss 0 (additional s (slotLimit s (ss.length+1)) 1 ss)
      v ready aligned (by simp [runSize]) h).symm

#print axioms collapsedMarkers
#print axioms exactCount
#print axioms singleMarkerStep
#print axioms replayStep
#print axioms replaySeries
#print axioms sameGroup

end Ghost.TailRead

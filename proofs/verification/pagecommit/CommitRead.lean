import CommitPlan

namespace Ghost.PageCommit
open Ghost.SnapshotPages

-- A pending record is already decoded. It causes no database operation.
def pointActions (p : Pending) (i : Nat) : List LeafAction :=
  if (p i).isSome then [] else [.point i]

def lookupLoop (s : LeafSource) (p : Pending) : List Nat → LeafResult
  | [] => ⟨[],.ok []⟩
  | i::is =>
    match atSlot s p i with
    | .error e => ⟨pointActions p i,.error e⟩
    | .ok n =>
      let tail := lookupLoop s p is
      ⟨pointActions p i ++ tail.actions, prependNote n tail.result⟩

-- Keep the number of successful slots even on failure, as returned by
-- readPagePrefix. The caller discards these values on any failure.
structure Loaded where
  actions : List LeafAction
  notes : List Note
  failure : Option LeafError

def advance (i : Nat) (n : Note) (tail : Loaded) : Loaded :=
  ⟨.advance i :: tail.actions, n :: tail.notes, tail.failure⟩

def load (s : LeafSource) : List Nat → Loaded
  | [] => ⟨[.release],[],none⟩
  | i::is =>
    match probe s i with
    | none => ⟨[.advance i,.release],[],none⟩
    | some (.error e) => ⟨[.advance i,.release],[],some e⟩
    | some (.ok n) => advance i n (load s is)

def acquire (s : LeafSource) (p : Pending) (disk : Bool) (openError : Option Nat) (is : List Nat) : Loaded :=
  let n := scanCount p is
  if startScan n disk then
    match openError with
    | some e => ⟨[],[],some (.database e)⟩
    | none => load s (is.take n)
  else ⟨[],[],none⟩

def joinNotes (ns : List Note) : Except LeafError (List Note) → Except LeafError (List Note)
  | .ok rest => .ok (ns ++ rest)
  | .error e => .error e

def resume (s : LeafSource) (p : Pending) (is : List Nat) (head : Loaded) : LeafResult :=
  match head.failure with
  | some e => ⟨head.actions,.error e⟩
  | none =>
    let tail := lookupLoop s p (is.drop (retry head.notes.length))
    ⟨head.actions ++ tail.actions,joinNotes head.notes tail.result⟩

def readPage (s : LeafSource) (p : Pending) (disk : Bool) (openError : Option Nat) (is : List Nat) :=
  resume s p is (acquire s p disk openError is)

theorem pendingFirst (s : LeafSource) (p : Pending) (i : Nat) (n : Note) (is : List Nat)
    (hit : p i = some n) :
    lookupLoop s p (i::is) =
      ⟨(lookupLoop s p is).actions, prependNote n (lookupLoop s p is).result⟩ := by
  rw [lookupLoop]
  simp [atSlot,pointActions,hit]

theorem originalLookup (s : LeafSource) (p : Pending) (is : List Nat) (free : Free p is) :
    (lookupLoop s p is).result = pointRead s is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have hd := free i (by simp)
    have tl := ih (fun k h => free k (by simp [h]))
    rw [lookupLoop,pointRead]
    cases h : decodeLeaf i (s.point i) <;> simp [atSlot,hd,h,tl]

theorem continueAfterHit (s : LeafSource) (p : Pending) (i : Nat) (is : List Nat)
    (n : Note) (tail : Loaded) :
    (resume s p (i::is) (advance i n tail)).result =
      prependNote n (resume s p is tail).result := by
  cases h : tail.failure
  · simp [advance,resume,h,retry]
    cases (lookupLoop s p (is.drop tail.notes.length)).result <;> rfl
  · simp [advance,resume,h,prependNote]

theorem retryHere (s : LeafSource) (p : Pending) (i : Nat) (is : List Nat)
    (gap : nextWord s i = .absent) :
    resume s p (i::is) (load s (i::is)) =
      ⟨[.advance i,.release] ++ (lookupLoop s p (i::is)).actions,
       (lookupLoop s p (i::is)).result⟩ := by
  rw [load]
  simp [probe,gap,resume,retry]
  cases (lookupLoop s p (i::is)).result <;> rfl

theorem stopAtError (s : LeafSource) (p : Pending) (i : Nat) (is : List Nat) (e : LeafError)
    (bad : probe s i = some (.error e)) :
    resume s p (i::is) (load s (i::is)) = ⟨[.advance i,.release],.error e⟩ := by
  simp [load,bad,resume]

theorem emptyPrefix (s : LeafSource) (p : Pending) (is : List Nat) (actions : List LeafAction) :
    (resume s p is ⟨actions,[],none⟩).result = (lookupLoop s p is).result := by
  simp [resume,retry]
  cases (lookupLoop s p is).result <;> rfl

-- No assumption on the unscanned suffix, including any later persisted
-- slots. A gap always resumes at the same point in the pending-first loop.
theorem loadRefines (s : LeafSource) (p : Pending) (pre post : List Nat)
    (free : Free p pre) (ok : Consistent s pre) :
    (resume s p (pre ++ post) (load s pre)).result = (lookupLoop s p (pre ++ post)).result := by
  induction pre with
  | nil => exact emptyPrefix _ _ _ _
  | cons i pre ih =>
    have hd := free i (by simp)
    have tl := ih (fun k h => free k (by simp [h])) (fun k h => ok k (by simp [h]))
    rw [List.cons_append,load]
    by_cases gap : nextWord s i = .absent
    · rw [show probe s i = none by simp [probe,gap]]
      exact emptyPrefix _ _ _ _
    have eq := ok i (by simp) gap
    rw [lookupLoop]
    cases h : decodeLeaf i (s.point i) with
    | error e =>
      have seen : probe s i = some (.error e) := by
        unfold probe
        rw [if_neg gap,eq,h]
      simp [seen,atSlot,hd,h,resume]
    | ok n =>
      have seen : probe s i = some (.ok n) := by
        unfold probe
        rw [if_neg gap,eq,h]
      rw [seen]
      simp [atSlot,hd,h,continueAfterHit,tl]

theorem pointOnly (s : LeafSource) (p : Pending) (is : List Nat)
    (disk : Bool) (err : Option Nat) (skip : scanCount p is < 8 ∨ disk = false) :
    readPage s p disk err is = lookupLoop s p is := by
  have no : startScan (scanCount p is) disk = false := by
    rw [eligible]
    rcases skip with short | other
    · simp [scanEligible,scanThreshold,Nat.not_le_of_lt short]
    · simp [scanEligible,other]
  simp [readPage,acquire,no,resume,retry]
  generalize lookupLoop s p is = rest
  cases rest with
  | mk actions result => cases result <;> rfl

theorem closedDB (s : LeafSource) (p : Pending) (is : List Nat) (e : Nat)
    (large : 8 ≤ scanCount p is) :
    readPage s p true (some e) is = ⟨[],.error (.database e)⟩ := by
  simp [readPage,acquire,eligible,scanRoute,large,resume]

theorem sameRead (s : LeafSource) (p : Pending) (is : List Nat) (disk : Bool)
    (ok : Consistent s (is.take (scanCount p is))) :
    (readPage s p disk none is).result = (lookupLoop s p is).result := by
  have eq := loadRefines s p (is.take (scanCount p is)) (is.drop (scanCount p is)) (prefixFree p is) ok
  rw [List.take_append_drop] at eq
  unfold readPage acquire
  dsimp only
  split
  · exact eq
  · exact emptyPrefix _ _ _ _

#print axioms pendingFirst
#print axioms originalLookup
#print axioms continueAfterHit
#print axioms retryHere
#print axioms stopAtError
#print axioms emptyPrefix
#print axioms loadRefines
#print axioms pointOnly
#print axioms closedDB
#print axioms sameRead

end Ghost.PageCommit

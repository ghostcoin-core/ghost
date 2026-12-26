import PageHistory
import PageNotes

namespace Ghost.SnapshotPages

-- The position supplied to Next is the requested slot. The observed key
-- may instead be from a different prefix, have another width, or skip it.
-- The file values in this model are immutable copies at observation time.
inductive LeafWord where
  | absent
  | failed (code : Nat)
  | found (raw : Bytes)
  deriving DecidableEq

inductive Probe where
  | exhausted
  | failed (code : Nat)
  | key (size : Nat) (stem : Bytes) (pos : Nat) (word : LeafWord)
  deriving DecidableEq

structure LeafSource where
  stem : Bytes
  point : Nat → LeafWord
  disk : Nat → Probe

def nextWord (s : LeafSource) (i : Nat) :=
  match s.disk i with
  | .exhausted => LeafWord.absent
  | .failed e => .failed e
  | .key size stem pos word =>
    if scanKey size s.stem.length (stem == s.stem) pos i then word else .absent

theorem exactScanKey (size : Nat) (stem expect : Bytes) (pos i : Nat) :
    scanKey size expect.length (stem == expect) pos i = true ↔
      size = expect.length+4 ∧ stem = expect ∧ pos = i := by
  simp [scanKey,suffixBytes,and_assoc]

theorem scanRoute (n : Nat) (disk : Bool) :
    scanEligible n disk = true ↔ 8 ≤ n ∧ disk = true := by
  simp [scanEligible,scanThreshold]

inductive LeafError where
  | database (code : Nat)
  | missing (pos : Nat)
  | width (size : Nat)
  deriving DecidableEq

def decodeLeaf (i : Nat) : LeafWord → Except LeafError Note
  | .absent => .error (.missing i)
  | .failed e => .error (.database e)
  | .found raw =>
    match storedValue raw with
    | some (_,n) => .ok n
    | none => .error (.width raw.length)

theorem decodeValidLeaf (i : Nat) (number : Bytes) (n : Note)
    (size : number.length = 8) (valid : n.valid) :
    decodeLeaf i (.found (stored number n)) = .ok n := by
  simp [decodeLeaf,storedRoundTrip number n size valid]

theorem decodeInvalidLeaf (i : Nat) (raw : Bytes) (bad : raw.length ≠ 420 ∧ raw.length ≠ 436) :
    decodeLeaf i (.found raw) = .error (.width raw.length) := by
  have no : storedValue raw = none := by
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro pair h
    have someValue : (storedValue raw).isSome = true := by rw [show storedValue raw = some pair from h]; rfl
    rw [storedWidths] at someValue
    omega
  simp [decodeLeaf,no]

inductive LeafAction where
  | advance (i : Nat)
  | point (i : Nat)
  | release
  deriving DecidableEq

structure Fetch where
  actions : List LeafAction
  active : Bool
  word : LeafWord
  deriving DecidableEq

def fetch (s : LeafSource) (active : Bool) (i : Nat) : Fetch :=
  if active then
    match nextWord s i with
    | .absent => ⟨[.advance i,.release,.point i], false, s.point i⟩
    | word => ⟨[.advance i], true, word⟩
  else ⟨[.point i], false, s.point i⟩

theorem unexpectedKey (s : LeafSource) (i size : Nat) (stem : Bytes) (pos : Nat) (word : LeafWord)
    (got : s.disk i = .key size stem pos word)
    (unexpected : ¬(size = s.stem.length+4 ∧ stem = s.stem ∧ pos = i)) :
    fetch s true i = ⟨[.advance i,.release,.point i], false, s.point i⟩ := by
  have bad := mt (exactScanKey size stem s.stem pos i).mp unexpected
  simp [fetch,nextWord,got,bad]

theorem exactKey (s : LeafSource) (i : Nat) (raw : Bytes)
    (got : s.disk i = .key (s.stem.length+4) s.stem i (.found raw)) :
    fetch s true i = ⟨[.advance i], true, .found raw⟩ := by
  simp [fetch,nextWord,got,scanKey,suffixBytes]

def finishRead (active : Bool) : List LeafAction := if active then [.release] else []

structure LeafResult where
  actions : List LeafAction
  result : Except LeafError (List Note)

def prependNote (n : Note) : Except LeafError (List Note) → Except LeafError (List Note)
  | .ok ns => .ok (n::ns)
  | .error e => .error e

def walk (s : LeafSource) (active : Bool) : List Nat → LeafResult
  | [] => ⟨finishRead active, .ok []⟩
  | i::is =>
    let f := fetch s active i
    match decodeLeaf i f.word with
    | .error e => ⟨f.actions ++ finishRead f.active, .error e⟩
    | .ok n =>
      let rest := walk s f.active is
      ⟨f.actions ++ rest.actions, prependNote n rest.result⟩

def pointRead (s : LeafSource) : List Nat → Except LeafError (List Note)
  | [] => .ok []
  | i::is => match decodeLeaf i (s.point i) with
    | .error e => .error e
    | .ok n => prependNote n (pointRead s is)

-- Only the non-fallback answers need a relation to the point reader.
-- A gap, exhausted range or nil borrowed value is retried at the same key.
def Consistent (s : LeafSource) (indices : List Nat) :=
  ∀ i ∈ indices, nextWord s i ≠ .absent → nextWord s i = s.point i

theorem sameFetch (s : LeafSource) (active : Bool) (i : Nat)
    (ok : nextWord s i ≠ .absent → nextWord s i = s.point i) :
    (fetch s active i).word = s.point i := by
  cases active
  · rfl
  · cases h : nextWord s i <;> simp [fetch,h] at *
    · exact ok
    · exact ok

theorem sameLeafReads (s : LeafSource) (active : Bool) (is : List Nat)
    (ok : Consistent s is) : (walk s active is).result = pointRead s is := by
  induction is generalizing active with
  | nil => rfl
  | cons i is ih =>
    have head := sameFetch s active i (ok i (by simp))
    have tail : Consistent s is := fun j h => ok j (by simp [h])
    rw [walk,pointRead]
    simp only [head]
    cases decodeLeaf i (s.point i) <;> simp [ih _ tail]

theorem failedScan (s : LeafSource) (i e : Nat) (is : List Nat)
    (err : nextWord s i = .failed e) :
    walk s true (i::is) = ⟨[.advance i,.release], .error (.database e)⟩ := by
  rw [walk]
  simp [fetch,err,decodeLeaf,finishRead]

theorem fallbackRead (s : LeafSource) (i : Nat) (is : List Nat)
    (gap : nextWord s i = .absent) :
    walk s true (i::is) =
      ⟨[.advance i,.release] ++ (walk s false (i::is)).actions, (walk s false (i::is)).result⟩ := by
  rw [walk,walk]
  cases h : decodeLeaf i (s.point i) <;> simp [fetch,gap,h,finishRead]

#print axioms exactScanKey
#print axioms scanRoute
#print axioms decodeValidLeaf
#print axioms decodeInvalidLeaf
#print axioms unexpectedKey
#print axioms exactKey
#print axioms sameFetch
#print axioms sameLeafReads
#print axioms failedScan
#print axioms fallbackRead

end Ghost.SnapshotPages

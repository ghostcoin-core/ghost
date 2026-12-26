import CommitLease

namespace Ghost.PageCommit
open Ghost.SnapshotPages

def OnDisk (s : LeafSource) (row : Nat → Note) (is : List Nat) :=
  ∀ i ∈ is, probe s i = some (.ok (row i))

def InBlock (p : Pending) (row : Nat → Note) (is : List Nat) :=
  ∀ i ∈ is, p i = some (row i)

theorem storedProbe (s : LeafSource) (i : Nat) (n : Note) (height : Bytes)
    (key : s.disk i = .key (s.stem.length+4) s.stem i (.found (stored height n)))
    (width : height.length = 8) (valid : n.valid) :
    probe s i = some (.ok n) := by
  have hit : nextWord s i = .found (stored height n) := by
    simp [nextWord,key,scanKey,suffixBytes]
  simp [probe,hit,decodeValidLeaf _ _ _ width valid]

theorem prefixTrace (s : LeafSource) (row : Nat → Note) (pre post : List Nat)
    (live : OnDisk s row pre) :
    load s (pre ++ post) =
      ⟨pre.map LeafAction.advance ++ (load s post).actions,
       pre.map row ++ (load s post).notes,(load s post).failure⟩ := by
  induction pre with
  | nil => simp
  | cons i is ih =>
    have head := live i (by simp)
    have tail := ih (fun j h => live j (by simp [h]))
    rw [List.cons_append,load,head]
    simp [advance,tail]

theorem gapTrace (s : LeafSource) (row : Nat → Note) (pre post : List Nat) (i : Nat)
    (live : OnDisk s row pre) (gap : nextWord s i = .absent) :
    load s (pre ++ i::post) =
      ⟨pre.map LeafAction.advance ++ [.advance i,.release],pre.map row,none⟩ := by
  rw [prefixTrace _ _ _ _ live]
  simp [load,probe,gap]

theorem failedTrace (s : LeafSource) (p : Pending) (row : Nat → Note)
    (pre post rest : List Nat) (i : Nat) (e : LeafError)
    (live : OnDisk s row pre) (bad : probe s i = some (.error e)) :
    resume s p (pre ++ i::post ++ rest) (load s (pre ++ i::post)) =
      ⟨pre.map LeafAction.advance ++ [.advance i,.release],.error e⟩ := by
  rw [prefixTrace _ _ _ _ live]
  simp [load,bad,resume]

theorem fallbackTrace (s : LeafSource) (p : Pending) (row : Nat → Note)
    (pre post rest : List Nat) (i : Nat) (live : OnDisk s row pre)
    (gap : nextWord s i = .absent) :
    resume s p (pre ++ i::post ++ rest) (load s (pre ++ i::post)) =
      ⟨pre.map LeafAction.advance ++ [.advance i,.release] ++ (lookupLoop s p (i::post ++ rest)).actions,
       joinNotes (pre.map row) (lookupLoop s p (i::post ++ rest)).result⟩ := by
  rw [gapTrace _ _ _ _ _ live gap]
  simp [resume,retry]

theorem suffixCount (p : Pending) (row : Nat → Note) (pre pending : List Nat)
    (free : Free p pre) (block : InBlock p row pending) :
    scanCount p (pre ++ pending) = pre.length := by
  induction pre with
  | nil =>
    cases pending with
    | nil => rfl
    | cons i is => simp [scanCount,block i (by simp)]
  | cons j js ih =>
    have hd := free j (by simp)
    have tl := ih (fun k h => free k (by simp [h]))
    simp [scanCount,hd,tl]

theorem blockOnly (s : LeafSource) (p : Pending) (row : Nat → Note) (is : List Nat)
    (block : InBlock p row is) :
    lookupLoop s p is = ⟨[],.ok (is.map row)⟩ := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have tl := ih (fun j h => block j (by simp [h]))
    rw [pendingFirst _ _ _ _ _ (block i (by simp)),tl]
    rfl

-- For an ordinary closing block all persisted records precede all
-- incoming ones. There is exactly one advance per persisted leaf, one
-- release and no point operation in this page branch.
theorem densePage (s : LeafSource) (p : Pending) (row : Nat → Note)
    (pre pending : List Nat) (free : Free p pre) (block : InBlock p row pending)
    (disk : OnDisk s row pre) (long : 8 ≤ pre.length) :
    readPage s p true none (pre ++ pending) =
      ⟨pre.map LeafAction.advance ++ [.release],.ok ((pre ++ pending).map row)⟩ := by
  have cut := suffixCount p row pre pending free block
  have scan := prefixTrace s row pre [] disk
  rw [List.append_nil] at scan
  have tail := blockOnly s p row pending block
  simp [readPage,acquire,cut,eligible,scanRoute,long,scan,load,resume,retry,tail,joinNotes]

theorem firstLookupFailure (s : LeafSource) (p : Pending) (pre post : List Nat)
    (i : Nat) (e : LeafError) (valid : ∀ j ∈ pre, ∃ n, atSlot s p j = .ok n)
    (bad : atSlot s p i = .error e) :
    (lookupLoop s p (pre ++ i::post)).result = .error e := by
  induction pre with
  | nil => simp [lookupLoop,bad]
  | cons j js ih =>
    obtain ⟨n,hd⟩ := valid j (by simp)
    have tl := ih (fun k h => valid k (by simp [h]))
    simp [lookupLoop,hd,tl,prependNote]

theorem firstFailurePreserved (s : LeafSource) (p : Pending) (pre post : List Nat)
    (disk : Bool) (i : Nat) (e : LeafError) (valid : ∀ j ∈ pre, ∃ n, atSlot s p j = .ok n)
    (bad : atSlot s p i = .error e)
    (ok : Consistent s ((pre ++ i::post).take (scanCount p (pre ++ i::post)))) :
    (readPage s p disk none (pre ++ i::post)).result = .error e := by
  rw [sameRead _ _ _ _ ok,firstLookupFailure _ _ _ _ _ _ valid bad]

#print axioms storedProbe
#print axioms prefixTrace
#print axioms gapTrace
#print axioms failedTrace
#print axioms fallbackTrace
#print axioms suffixCount
#print axioms blockOnly
#print axioms densePage
#print axioms firstLookupFailure
#print axioms firstFailurePreserved

end Ghost.PageCommit

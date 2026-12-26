import PageBucketScan

namespace Ghost.SnapshotPages

structure TagBounds where
  low : Nat
  high : Nat

def payloadTag (raw : Bytes) : Nat :=
  match raw with
  | a::b::c::_ => tagNumber a b c
  | _ => 0

def bucketTagNumber (n : Note) : Nat := payloadTag n.payload

theorem packedBucketTag (n : Note) (valid : n.valid) :
    payloadTag (copiedTag (packed n)) = bucketTagNumber n := by
  rw [noteTag n valid]
  unfold bucketTagNumber tagBytes
  generalize n.payload = data
  match data with
  | [] | [_] | [_,_] | _::_::_::_ => rfl

def acceptsTag (tags : TagBounds) (n : Note) : Bool :=
  tagWithin tags.low tags.high (bucketTagNumber n)

theorem acceptedTag (tags : TagBounds) (n : Note) :
    acceptsTag tags n = true ↔ tags.low ≤ bucketTagNumber n ∧ bucketTagNumber n ≤ tags.high := by
  simp [acceptsTag,tagWithin]

inductive BucketError where
  | read (e : LeafError)
  | wrongTag (pos : Nat)
  deriving DecidableEq

abbrev BucketRows := List (Nat × Note)

structure BucketResult where
  actions : List LeafAction
  result : Except BucketError BucketRows

def checkedLeaf (tags : TagBounds) (pos : Nat) (raw : LeafWord) : Except BucketError Note :=
  match decodeLeaf pos raw with
  | .error e => .error (.read e)
  | .ok n => if acceptsTag tags n then .ok n else .error (.wrongTag pos)

theorem leafBeforeTag (tags : TagBounds) (pos : Nat) (raw : LeafWord) (e : LeafError)
    (err : decodeLeaf pos raw = .error e) :
    checkedLeaf tags pos raw = .error (.read e) := by
  simp [checkedLeaf,err]

theorem checkedBucketRecord (tags : TagBounds) (pos : Nat) (height : Bytes) (n : Note)
    (width : height.length = 8) (ok : n.valid) :
    checkedLeaf tags pos (.found (stored height n)) =
      if tags.low ≤ bucketTagNumber n ∧ bucketTagNumber n ≤ tags.high then Except.ok n else Except.error (BucketError.wrongTag pos) := by
  simp [checkedLeaf,decodeValidLeaf pos height n width ok,acceptedTag]

def pushRow (pos : Nat) (n : Note) : Except BucketError BucketRows → Except BucketError BucketRows
  | .ok rest => .ok ((pos,n)::rest)
  | .error e => .error e

def pointBucket (s : LeafSource) (tags : TagBounds) : List Nat → Except BucketError BucketRows
  | [] => .ok []
  | i::is =>
    match checkedLeaf tags i (s.point i) with
    | .error e => .error e
    | .ok n => pushRow i n (pointBucket s tags is)

def bucketWalk (s : LeafSource) (tags : TagBounds) (active : Bool) (next : Nat) :
    List Nat → BucketResult
  | [] => ⟨finishRead active,.ok []⟩
  | i::is =>
    let f := seekBucket s active next i
    match checkedLeaf tags i f.word with
    | .error e => ⟨f.actions ++ finishRead f.active, .error e⟩
    | .ok n =>
      let rest := bucketWalk s tags f.active (i+1) is
      ⟨f.actions ++ rest.actions, pushRow i n rest.result⟩

theorem bucketStop (s : LeafSource) (tags : TagBounds) (active : Bool) (next i : Nat)
    (is : List Nat) (e : BucketError)
    (failed : checkedLeaf tags i (seekBucket s active next i).word = .error e) :
    bucketWalk s tags active next (i::is) =
      ⟨(seekBucket s active next i).actions ++ finishRead (seekBucket s active next i).active,
       .error e⟩ := by
  rw [bucketWalk]
  simp [failed]

theorem bucketBalanced (s : LeafSource) (tags : TagBounds) (active : Bool) (next : Nat)
    (is : List Nat) : balanced active (bucketWalk s tags active next is).actions := by
  induction is generalizing active next with
  | nil => exact balancedFinish _
  | cons i is ih =>
    rw [bucketWalk]
    dsimp only
    split
    · exact seekBalanced _ _ _ _ _ (balancedFinish _)
    · exact seekBalanced _ _ _ _ _ (ih _ _)

theorem sameBucketWalk (s : LeafSource) (tags : TagBounds) (active : Bool) (next : Nat)
    (is : List Nat) (ok : Consistent s is) :
    (bucketWalk s tags active next is).result = pointBucket s tags is := by
  induction is generalizing active next with
  | nil => rfl
  | cons i is ih =>
    have head := sameBucketWord s active next i (ok i (by simp))
    have tail : Consistent s is := fun j h => ok j (by simp [h])
    rw [bucketWalk, pointBucket]
    simp only [head]
    cases checkedLeaf tags i (s.point i) <;> simp [ih _ _ tail]

theorem bucketOnlyPoints (s : LeafSource) (tags : TagBounds) (next : Nat) (is : List Nat) :
    (bucketWalk s tags false next is).result = pointBucket s tags is := by
  induction is generalizing next with
  | nil => rfl
  | cons i is ih =>
    rw [bucketWalk,pointBucket]
    cases h : checkedLeaf tags i (s.point i) <;> simp [seekBucket,fetch,h,ih]

theorem firstBucketFailure (s : LeafSource) (tags : TagBounds) (pre post : List Nat)
    (i : Nat) (e : BucketError)
    (prior : ∀ j ∈ pre, ∃ n, checkedLeaf tags j (s.point j) = .ok n)
    (failed : checkedLeaf tags i (s.point i) = .error e) :
    pointBucket s tags (pre ++ i::post) = .error e := by
  induction pre with
  | nil => simp [pointBucket,failed]
  | cons j js ih =>
    obtain ⟨n,ok⟩ := prior j (by simp)
    have tail := ih (fun k h => prior k (by simp [h]))
    simp [pointBucket,ok,tail,pushRow]

theorem acceptedPositions (s : LeafSource) (tags : TagBounds) (is : List Nat) (rows : BucketRows)
    (ok : pointBucket s tags is = .ok rows) :
    rows.map Prod.fst = is ∧ ∀ entry ∈ rows, acceptsTag tags entry.2 = true := by
  induction is generalizing rows with
  | nil =>
    simp [pointBucket] at ok
    subst rows
    simp
  | cons j js ih =>
    cases h : checkedLeaf tags j (s.point j) with
    | error e => simp [pointBucket,h] at ok
    | ok n =>
      have accepted : acceptsTag tags n = true := by
        unfold checkedLeaf at h
        split at h
        · contradiction
        · split at h
          · cases h
            assumption
          · contradiction
      cases tail : pointBucket s tags js with
      | error e => simp [pointBucket,h,tail,pushRow] at ok
      | ok rest =>
        obtain ⟨same,all⟩ := ih rest tail
        simp [pointBucket,h,tail,pushRow] at ok
        subst rows
        simp [same,accepted]
        exact fun a b => all (a,b)

theorem stepBound (s : LeafSource) (active : Bool) (next i last : Nat) (tail : List LeafAction)
    (within : i ≤ last)
    (bound : tail.countP advances ≤
      if (seekBucket s active next i).active then last+1-(i+1) else 0) :
    ((seekBucket s active next i).actions ++ tail).countP advances ≤
      if active then last+1-next else 0 := by
  rw [List.countP_append]
  have localBound := seekBound s active next i
  by_cases live : (seekBucket s active next i).active = true
  · obtain ⟨eq,small⟩ := seekKeepsScan _ _ _ _ live
    rw [if_pos live] at bound
    rw [if_pos eq] at localBound ⊢
    omega
  · rw [if_neg live] at bound
    by_cases enabled : active = true
    · rw [if_pos enabled] at localBound ⊢
      omega
    · rw [if_neg enabled] at localBound ⊢
      omega

theorem bucketBound (s : LeafSource) (tags : TagBounds) (active : Bool) (next last : Nat)
    (is : List Nat) (bounded : ∀ i ∈ is, i ≤ last) :
    (bucketWalk s tags active next is).actions.countP advances ≤
      if active then last+1-next else 0 := by
  induction is generalizing active next with
  | nil => cases active <;> simp [bucketWalk,finishRead,advances]
  | cons i is ih =>
    have within := bounded i (by simp)
    have tail := fun a n => ih a n (fun j h => bounded j (by simp [h]))
    rw [bucketWalk]
    dsimp only
    split
    · apply stepBound _ _ _ _ _ _ within
      cases (seekBucket s active next i).active <;> simp [finishRead,advances]
    · exact stepBound _ _ _ _ _ _ within (tail _ _)

#print axioms packedBucketTag
#print axioms acceptedTag
#print axioms leafBeforeTag
#print axioms checkedBucketRecord
#print axioms bucketStop
#print axioms bucketBalanced
#print axioms sameBucketWalk
#print axioms bucketOnlyPoints
#print axioms firstBucketFailure
#print axioms acceptedPositions
#print axioms stepBound
#print axioms bucketBound

end Ghost.SnapshotPages

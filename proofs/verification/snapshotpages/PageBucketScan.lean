import PageLease

namespace Ghost.SnapshotPages

-- A failed intervening read is distinct from a failed requested read.
-- No intervening value is decoded. Only selected positions need to agree
-- with the point reader, even when an omitted slot is unreadable.
def skipped (s : LeafSource) (pos : Nat) : List Nat → Fetch
  | [] => fetch s true pos
  | j::js =>
    match nextWord s j with
    | .found _ =>
      let rest := skipped s pos js
      {rest with actions := .advance j :: rest.actions}
    | _ => ⟨[.advance j,.release,.point pos],false,s.point pos⟩

def seekBucket (s : LeafSource) (active : Bool) (next pos : Nat) : Fetch :=
  if active then
    if next ≤ pos then skipped s pos (List.range' next (pos-next))
    else ⟨[.release,.point pos],false,s.point pos⟩
  else fetch s false pos

theorem bucketRoute (size first last : Nat) :
    bucketDense size first last = true ↔
    8 ≤ size ∧ last+1-first ≤ 16384 ∧ last+1-first ≤ 4*size := by
  simp [bucketDense,scanThreshold,bucketLimit,and_assoc]

theorem skipRange (next pos j : Nat) :
    j ∈ List.range' next (pos-next) ↔ next ≤ j ∧ j < pos := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i,small,eq⟩
    omega
  · intro h
    exact ⟨j-next,by omega,by omega⟩

theorem noSkippedRead (s : LeafSource) (pos : Nat) :
    seekBucket s true pos pos = fetch s true pos := by
  simp [seekBucket,skipped]

theorem duplicatePosition (s : LeafSource) (next pos : Nat) (past : pos < next) :
    seekBucket s true next pos = ⟨[.release,.point pos],false,s.point pos⟩ := by
  simp [seekBucket,Nat.not_le_of_lt past]

theorem skipFailure (s : LeafSource) (pos j : Nat) (js : List Nat)
    (unread : ¬∃ data, nextWord s j = .found data) :
    skipped s pos (j::js) = ⟨[.advance j,.release,.point pos],false,s.point pos⟩ := by
  cases h : nextWord s j <;> simp [skipped,h] at *

theorem successfulSkips (s : LeafSource) (pos : Nat) (js : List Nat)
    (ok : ∀ j ∈ js, ∃ data, nextWord s j = .found data) :
    skipped s pos js =
      {fetch s true pos with actions := js.map LeafAction.advance ++ (fetch s true pos).actions} := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨data,h⟩ := ok j (by simp)
    have tail := ih (fun k hk => ok k (by simp [hk]))
    simp [skipped,h,tail]

theorem skippedWord (s : LeafSource) (pos : Nat) (js : List Nat)
    (agree : nextWord s pos ≠ .absent → nextWord s pos = s.point pos) :
    (skipped s pos js).word = s.point pos := by
  induction js with
  | nil => exact sameFetch s true pos agree
  | cons j js ih =>
    cases h : nextWord s j <;> simp [skipped,h,ih]

theorem sameBucketWord (s : LeafSource) (active : Bool) (next pos : Nat)
    (agree : nextWord s pos ≠ .absent → nextWord s pos = s.point pos) :
    (seekBucket s active next pos).word = s.point pos := by
  cases active
  · rfl
  · by_cases h : next ≤ pos
    · simp [seekBucket,h,skippedWord _ _ _ agree]
    · simp [seekBucket,h]

theorem skippedBalanced (s : LeafSource) (pos : Nat) (js : List Nat) (tail : List LeafAction)
    (ok : balanced (skipped s pos js).active tail) :
    balanced true ((skipped s pos js).actions ++ tail) := by
  induction js with
  | nil => exact balancedFetch _ _ _ _ ok
  | cons j js ih =>
    cases h : nextWord s j <;> simp [skipped,h,balanced] at * <;> first | assumption | exact ih ok

theorem seekBalanced (s : LeafSource) (active : Bool) (next pos : Nat) (tail : List LeafAction)
    (ok : balanced (seekBucket s active next pos).active tail) :
    balanced active ((seekBucket s active next pos).actions ++ tail) := by
  cases active
  · exact balancedFetch _ _ _ _ ok
  · by_cases h : next ≤ pos
    · simp [seekBucket,h] at ok ⊢
      exact skippedBalanced _ _ _ _ ok
    · simpa [seekBucket,h,balanced] using ok

def advances : LeafAction → Bool
  | .advance _ => true
  | _ => false

theorem skippedBound (s : LeafSource) (pos : Nat) (js : List Nat) :
    (skipped s pos js).actions.countP advances ≤ js.length+1 := by
  induction js with
  | nil =>
    cases h : nextWord s pos <;> simp [skipped,fetch,h,advances]
  | cons j js ih =>
    cases h : nextWord s j <;> simp [skipped,h,advances] <;> omega

theorem seekBound (s : LeafSource) (active : Bool) (next pos : Nat) :
    (seekBucket s active next pos).actions.countP advances ≤
      if active then pos+1-next else 0 := by
  cases active
  · simp [seekBucket,fetch,advances]
  · by_cases h : next ≤ pos
    · have bound := skippedBound s pos (List.range' next (pos-next))
      simp [seekBucket,h] at bound ⊢
      omega
    · simp [seekBucket,h,advances]

theorem seekKeepsScan (s : LeafSource) (active : Bool) (next pos : Nat)
    (live : (seekBucket s active next pos).active = true) :
    active = true ∧ next ≤ pos := by
  cases active
  · simp [seekBucket,fetch] at live
  · by_cases h : next ≤ pos <;> simp [seekBucket,h] at *

#print axioms bucketRoute
#print axioms skipRange
#print axioms noSkippedRead
#print axioms duplicatePosition
#print axioms skipFailure
#print axioms successfulSkips
#print axioms skippedWord
#print axioms sameBucketWord
#print axioms skippedBalanced
#print axioms seekBalanced
#print axioms skippedBound
#print axioms seekBound
#print axioms seekKeepsScan

end Ghost.SnapshotPages

import PageRead

namespace Ghost.SnapshotPages

-- An active scan owns a database iterator. A point read is legal only
-- after release. Deferred Release on an already released iterator has no
-- effect and is omitted from this trace of actual storage operations.
def balanced : Bool → List LeafAction → Prop
  | active, [] => active = false
  | active, .advance _ :: rest => active = true ∧ balanced true rest
  | active, .point _ :: rest => active = false ∧ balanced false rest
  | active, .release :: rest => active = true ∧ balanced false rest

theorem balancedFinish (active : Bool) : balanced active (finishRead active) := by
  cases active <;> simp [finishRead,balanced]

theorem balancedFetch (s : LeafSource) (active : Bool) (i : Nat) (tail : List LeafAction)
    (rest : balanced (fetch s active i).active tail) :
    balanced active ((fetch s active i).actions ++ tail) := by
  cases active
  · simpa [fetch,balanced] using rest
  · cases h : nextWord s i <;> simp [fetch,h,balanced] at * <;> exact rest

theorem releasedBeforeReturn (s : LeafSource) (active : Bool) (is : List Nat) :
    balanced active (walk s active is).actions := by
  induction is generalizing active with
  | nil => exact balancedFinish _
  | cons i is ih =>
    rw [walk]
    dsimp only
    split
    · exact balancedFetch _ _ _ _ (balancedFinish _)
    · exact balancedFetch _ _ _ _ (ih _)

theorem oneRelease (active : Bool) (events : List LeafAction) (ok : balanced active events) :
    events.count .release = if active then 1 else 0 := by
  induction events generalizing active with
  | nil => simp [balanced] at ok; simp [ok]
  | cons action rest ih =>
    cases action <;> simp only [balanced] at ok <;>
      simp [ok.1,ih _ ok.2]

theorem scanReleaseCount (s : LeafSource) (active : Bool) (is : List Nat) :
    (walk s active is).actions.count .release = if active then 1 else 0 :=
  oneRelease _ _ (releasedBeforeReturn s active is)

theorem onlyPointReads (s : LeafSource) (is : List Nat) :
    (walk s false is).result = pointRead s is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [walk,pointRead]
    cases h : decodeLeaf i (s.point i) <;> simp [fetch,h,ih]

theorem pointPrefix (s : LeafSource) (is : List Nat) :
    (walk s false is).actions.IsPrefix (is.map LeafAction.point) := by
  induction is with
  | nil => simp [walk,finishRead]
  | cons i is ih =>
    rw [walk]
    cases h : decodeLeaf i (s.point i) with
    | error e =>
      refine ⟨is.map LeafAction.point,?_⟩
      simp [fetch,h,finishRead]
    | ok n =>
      obtain ⟨tail,eq⟩ := ih
      refine ⟨tail,?_⟩
      simp [fetch,h,eq]

-- Primary I/O, extraction and width failures all end the operation
-- before visiting a later position. A successful prefix is discarded.
theorem failedAtFront (s : LeafSource) (active : Bool) (i : Nat) (is : List Nat) (e : LeafError)
    (failed : decodeLeaf i (fetch s active i).word = .error e) :
    walk s active (i::is) =
      ⟨(fetch s active i).actions ++ finishRead (fetch s active i).active,.error e⟩ := by
  rw [walk]
  simp [failed]

theorem firstLeafFailure (s : LeafSource) (active : Bool) (pre post : List Nat)
    (i : Nat) (e : LeafError) (agree : Consistent s (pre ++ i::post))
    (prior : ∀ j ∈ pre, ∃ n, decodeLeaf j (s.point j) = .ok n)
    (failed : decodeLeaf i (s.point i) = .error e) :
    (walk s active (pre ++ i::post)).result = .error e := by
  rw [sameLeafReads _ _ _ agree]
  clear agree
  induction pre with
  | nil => simp [pointRead,failed]
  | cons j js ih =>
    obtain ⟨n,ok⟩ := prior j (by simp)
    have tail := ih (fun k h => prior k (by simp [h]))
    simp [pointRead,ok,tail,prependNote]

-- The selection occurs after checking the view and sizing its page.
-- The optional acquisition error is observed only on the ordered path.
def rangeRead (s : LeafSource) (disk : Bool) (openError : Option Nat) (is : List Nat) : LeafResult :=
  if scanEligible is.length disk then
    match openError with
    | some e => ⟨[], .error (.database e)⟩
    | none => walk s true is
  else walk s false is

theorem refusedAcquisition (s : LeafSource) (is : List Nat) (size : 8 ≤ is.length) (e : Nat) :
    rangeRead s true (some e) is = ⟨[],.error (.database e)⟩ := by
  simp [rangeRead,scanRoute,size]

theorem shortOrWrapped (s : LeafSource) (disk : Bool) (openError : Option Nat)
    (is : List Nat) (fallback : is.length < 8 ∨ disk = false) :
    rangeRead s disk openError is = walk s false is := by
  rcases fallback with short | other
  · simp [rangeRead,scanRoute, Nat.not_le_of_lt short]
  · simp [rangeRead,scanRoute,other]

theorem emptyRead (s : LeafSource) (disk : Bool) (openError : Option Nat) :
    rangeRead s disk openError [] = ⟨[],.ok []⟩ := rfl

-- At most one extra advance (the key retried as a point read) and
-- one physical release. The trace does not expand a point read's Has/Get.
theorem walkBound (s : LeafSource) (active : Bool) (is : List Nat) :
    (walk s active is).actions.length ≤ is.length + if active then 2 else 0 := by
  induction is generalizing active with
  | nil => cases active <;> simp [walk,finishRead]
  | cons i is ih =>
    have points := ih false
    have scan := ih true
    simp only [Bool.false_eq_true, if_false, Nat.add_zero, if_true] at points scan
    rw [walk]
    dsimp only
    split <;> cases active <;> cases h : nextWord s i <;>
      simp [fetch,h,finishRead] <;> omega

theorem allReadsBound (s : LeafSource) (disk : Bool) (failed : Option Nat) (count p : Nat) :
    (rangeRead s disk failed (positions count p)).actions.length ≤ 4098 := by
  have size := bufferSize count p
  unfold pageLeaves at size
  have bound := fun active => walkBound s active (positions count p)
  have point := bound false
  have scan := bound true
  simp only [Bool.false_eq_true, if_false, Nat.add_zero, if_true] at point scan
  unfold rangeRead
  split
  · cases failed
    · dsimp only
      omega
    · simp
  · omega

theorem allReleases (s : LeafSource) (disk : Bool) (failed : Option Nat) (is : List Nat) :
    (rangeRead s disk failed is).actions.count .release =
      if scanEligible is.length disk && failed.isNone then 1 else 0 := by
  cases failed <;> by_cases route : scanEligible is.length disk = true <;>
    simp [rangeRead,route,scanReleaseCount]

#print axioms walkBound
#print axioms allReadsBound
#print axioms allReleases
#print axioms balancedFinish
#print axioms balancedFetch
#print axioms releasedBeforeReturn
#print axioms oneRelease
#print axioms scanReleaseCount
#print axioms onlyPointReads
#print axioms pointPrefix
#print axioms failedAtFront
#print axioms firstLeafFailure
#print axioms refusedAcquisition
#print axioms shortOrWrapped
#print axioms emptyRead

end Ghost.SnapshotPages

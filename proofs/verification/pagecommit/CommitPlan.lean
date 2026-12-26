import CommitLayout

namespace Ghost.PageCommit
open Ghost.SnapshotPages

theorem onlyTrees (kind : Nat) : validTree kind = true ↔ kind = 0 ∨ kind = 1 := by
  simp [validTree]

theorem pageBoundary (valid : Bool) (last : Nat) :
    closes valid last = true ↔ valid = true ∧ last % 4096 = 4095 := by
  simp [closes,pageSize]
  omega

-- Go evaluates the guard at width 64 but adds and subtracts at width 32
-- when forming first. The final position may be the maximum uint32.
theorem startExact (last : Nat) (fits : last < modulus) (full : closes true last) :
    pageStart last + pageSize = last+1 ∧
    pageStart last = pageNumber last * pageLeaves ∧ pageNumber last < 2^20 := by
  rw [pageBoundary] at full
  unfold pageStart pageNumber pageSize pageLeaves modulus at *
  omega

theorem slotExact (last j : Nat) (fits : last < modulus) (full : closes true last)
    (bound : j < pageSize) :
    slotAt (pageStart last) j = pageStart last + j ∧ pageStart last + j ≤ last := by
  have base := (startExact last fits full).1
  unfold slotAt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

def pageSlots (last : Nat) := List.range' (pageStart last) pageSize

theorem fullPositions (last : Nat) (fits : last < modulus) (full : closes true last) :
    pageSlots last = positions (last+1) (pageNumber last) := by
  obtain ⟨base,index,_⟩ := startExact last fits full
  have size : occupied (pageNumber last) (last+1) = pageLeaves := by
    apply (fullPage _ _).mpr
    rw [Nat.add_mul, Nat.one_mul, ← index]
    exact Nat.le_of_eq base
  rw [pageSlots,positions,size,index]
  rfl

theorem finalPage :
    closes true 4294967295 = true ∧ pageStart 4294967295 = 4294963200 ∧
    slotAt (pageStart 4294967295) 4095 = 4294967295 ∧
    pageNumber 4294967295 = 1048575 := by decide

theorem eligible (n : Nat) (disk : Bool) :
    startScan n disk = scanEligible n disk := by
  simp [startScan,threshold,scanEligible,scanThreshold]
  by_cases short : n < 8
  · simp [short, Nat.not_le_of_lt short]
  · simp [short, Nat.le_of_not_lt short]

def Free (p : Pending) (is : List Nat) := ∀ i ∈ is, p i = none

theorem countBound (p : Pending) (is : List Nat) : scanCount p is ≤ is.length := by
  induction is with
  | nil => simp [scanCount]
  | cons i is ih => cases h : p i <;> simp [scanCount,h,ih]

theorem prefixFree (p : Pending) (is : List Nat) :
    Free p (is.take (scanCount p is)) := by
  induction is with
  | nil => simp [Free]
  | cons i is ih =>
    cases h : p i with
    | none => simpa [Free,scanCount,h] using ih
    | some n => simp [Free,scanCount,h]

theorem firstPending (p : Pending) (pre post : List Nat) (i : Nat) (n : Note)
    (free : Free p pre) (hit : p i = some n) :
    scanCount p (pre ++ i::post) = pre.length := by
  induction pre with
  | nil => simp [scanCount,hit]
  | cons j js ih =>
    have hd := free j (by simp)
    have tl := ih (fun k h => free k (by simp [h]))
    simp [scanCount,hd,tl]

theorem pendingLimit (p : Pending) (is : List Nat) (i : Nat) (n : Note)
    (member : i ∈ is) (hit : p i = some n) :
    scanCount p is < is.length := by
  apply Classical.byContradiction
  intro atEnd
  have eq := Nat.le_antisymm (countBound p is) (Nat.le_of_not_lt atEnd)
  have free := prefixFree p is
  rw [eq,List.take_length] at free
  have bad := free i member
  simp [hit] at bad

theorem pageLimit (p : Pending) (last : Nat) (n : Note)
    (fits : last < modulus) (full : closes true last) (hit : p last = some n) :
    scanCount p (pageSlots last) ≤ 4095 := by
  have endPos := (startExact last fits full).1
  unfold pageSize at endPos
  have member : last ∈ pageSlots last := by
    apply List.mem_range'.mpr
    exact ⟨4095,by unfold pageSize; omega,by omega⟩
  have limit := pendingLimit p _ _ _ member hit
  have size : (pageSlots last).length = 4096 := by simp [pageSlots,pageSize]
  rw [size] at limit
  omega

#print axioms onlyTrees
#print axioms pageBoundary
#print axioms startExact
#print axioms slotExact
#print axioms fullPositions
#print axioms finalPage
#print axioms eligible
#print axioms countBound
#print axioms prefixFree
#print axioms firstPending
#print axioms pendingLimit
#print axioms pageLimit

end Ghost.PageCommit

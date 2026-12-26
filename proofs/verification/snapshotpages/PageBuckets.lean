import PageBucketPlan

namespace Ghost.SnapshotPages

def useBucketScan (disk : Bool) (is : List Nat) :=
  bucketDense is.length (is.headD 0) (is.getLastD 0) && disk

def readBucket (s : LeafSource) (tags : TagBounds) (disk : Bool) (openError : Option Nat)
    (is : List Nat) : BucketResult :=
  if useBucketScan disk is then
    match openError with
    | some e => ⟨[],.error (.read (.database e))⟩
    | none => bucketWalk s tags true (is.headD 0) is
  else bucketWalk s tags false 0 is

theorem refusedBucket (s : LeafSource) (tags : TagBounds) (disk : Bool)
    (is : List Nat) (e : Nat) (scan : useBucketScan disk is = true) :
    readBucket s tags disk (some e) is = ⟨[],.error (.read (.database e))⟩ := by
  simp [readBucket,scan]

theorem bucketRelease (s : LeafSource) (tags : TagBounds) (disk : Bool) (openError : Option Nat)
    (is : List Nat) :
    (readBucket s tags disk openError is).actions.count .release =
      if useBucketScan disk is && openError.isNone then 1 else 0 := by
  have count := fun active next => oneRelease _ _ (bucketBalanced s tags active next is)
  cases openError <;> by_cases test : useBucketScan disk is = true <;> simp [readBucket,test,count]

theorem sparseBucket (s : LeafSource) (tags : TagBounds) (disk : Bool) (openError : Option Nat)
    (is : List Nat) (point : useBucketScan disk is = false) :
    (readBucket s tags disk openError is).result = pointBucket s tags is := by
  simp [readBucket,point,bucketOnlyPoints]

theorem sameBucket (s : LeafSource) (tags : TagBounds) (disk : Bool)
    (is : List Nat) (ok : Consistent s is) :
    (readBucket s tags disk none is).result = pointBucket s tags is := by
  unfold readBucket
  split
  · exact sameBucketWalk _ _ _ _ _ ok
  · exact bucketOnlyPoints _ _ _ _

theorem scanLimits (s : LeafSource) (tags : TagBounds) (disk : Bool) (openError : Option Nat)
    (is : List Nat) (order : is.Pairwise (· ≤ ·)) :
    let cost := (readBucket s tags disk openError is).actions.countP advances
    cost ≤ 16384 ∧ cost ≤ 4*is.length := by
  have limit := fun a n => bucketBound s tags a n _ is (atMostLast is order 0)
  unfold readBucket
  split
  · rename_i enabled
    have dense := (Bool.and_eq_true _ _).mp enabled
    obtain ⟨_,cap,ratio⟩ := (bucketRoute _ _ _).mp dense.1
    cases openError
    · have steps := limit true (is.headD 0)
      rw [if_pos rfl] at steps
      exact ⟨Nat.le_trans steps cap,Nat.le_trans steps ratio⟩
    · simp
  · have steps := limit false 0
    rw [if_neg (by decide)] at steps
    exact ⟨Nat.le_trans steps (Nat.zero_le _),Nat.le_trans steps (Nat.zero_le _)⟩

structure BucketReply where
  rows : BucketRows
  more : Bool
  next : Nat

def bucketReply (plan : BucketPlan) : Except BucketError BucketRows → Except BucketError BucketReply
  | .error e => .error e
  | .ok rows => .ok ⟨rows,plan.more,plan.next⟩

def requestBucket (s : LeafSource) (tags : TagBounds) (disk : Bool)
    (count start limit : Nat) (hits : List Nat) :=
  let plan := bucketPlan count start limit hits
  bucketReply plan (readBucket s tags disk none plan.positions).result

theorem bucketPageEquivalent (s : LeafSource) (tags : TagBounds) (disk : Bool)
    (count start limit : Nat) (hits : List Nat)
    (ok : Consistent s (bucketPlan count start limit hits).positions) :
    requestBucket s tags disk count start limit hits =
      bucketReply (bucketPlan count start limit hits)
        (pointBucket s tags (bucketPlan count start limit hits).positions) := by
  simp [requestBucket,sameBucket _ _ _ _ ok]

theorem acceptedBucketPage (s : LeafSource) (tags : TagBounds) (disk : Bool)
    (count start limit : Nat) (hits : List Nat) (reply : BucketReply)
    (ok : Consistent s (bucketPlan count start limit hits).positions)
    (good : requestBucket s tags disk count start limit hits = .ok reply) :
    reply.rows.map Prod.fst = (bucketPlan count start limit hits).positions ∧
    reply.more = (bucketPlan count start limit hits).more ∧
    reply.next = (bucketPlan count start limit hits).next ∧
    ∀ entry ∈ reply.rows, start ≤ entry.1 ∧ entry.1 < count ∧ acceptsTag tags entry.2 = true := by
  rw [bucketPageEquivalent _ _ _ _ _ _ _ ok] at good
  cases h : pointBucket s tags (bucketPlan count start limit hits).positions with
  | error e => simp [bucketReply,h] at good
  | ok rows =>
    obtain ⟨ordered,allowed⟩ := acceptedPositions _ _ _ rows h
    simp [bucketReply,h] at good
    subst reply
    refine ⟨ordered,rfl,rfl,?_⟩
    intro entry member
    have hit : entry.1 ∈ (bucketPlan count start limit hits).positions := by
      rw [←ordered]
      exact List.mem_map_of_mem member
    have inRange := selectedHit _ _ _ _ _ hit
    exact ⟨inRange.2.2,inRange.2.1,allowed _ member⟩

theorem bucketPageFailure (s : LeafSource) (tags : TagBounds) (disk : Bool)
    (count start limit : Nat) (hits pre post : List Nat) (i : Nat) (e : BucketError)
    (indices : (bucketPlan count start limit hits).positions = pre ++ i::post)
    (ok : Consistent s (pre ++ i::post))
    (before : ∀ j ∈ pre, ∃ n, checkedLeaf tags j (s.point j) = .ok n)
    (failed : checkedLeaf tags i (s.point i) = .error e) :
    requestBucket s tags disk count start limit hits = .error e := by
  unfold requestBucket
  simp [indices,sameBucket _ _ _ _ ok,firstBucketFailure _ _ _ _ _ _ before failed,bucketReply]

theorem selectedScanLimits (s : LeafSource) (tags : TagBounds) (disk : Bool)
    (openError : Option Nat) (count start limit : Nat) (hits : List Nat) :
    let indices := (bucketPlan count start limit hits).positions
    let cost := (readBucket s tags disk openError indices).actions.countP advances
    cost ≤ 16384 ∧ cost ≤ 4*indices.length :=
  scanLimits s tags disk openError _ (selectedOrder count start limit hits)

-- A readable run with strictly increasing selected positions never
-- calls the point reader. Unselected bytes can have arbitrary widths.
def ReadableRun (s : LeafSource) (first last : Nat) :=
  ∀ j, first ≤ j → j ≤ last → ∃ data, nextWord s j = .found data

def scanTrace (next : Nat) : List Nat → List LeafAction
  | [] => [.release]
  | i::is => (List.range' next (i-next)).map LeafAction.advance ++
      [.advance i] ++ scanTrace (i+1) is

theorem readThrough (s : LeafSource) (next i last : Nat) (ok : ReadableRun s next last)
    (le : next ≤ i) (hi : i ≤ last) :
    seekBucket s true next i =
      ⟨(List.range' next (i-next)).map LeafAction.advance ++ [.advance i],true,nextWord s i⟩ := by
  obtain ⟨raw,hit⟩ := ok i le hi
  have before : ∀ j ∈ List.range' next (i-next), ∃ data, nextWord s j = .found data := by
    intro j h
    rw [skipRange] at h
    exact ok j h.1 (by omega)
  simp [seekBucket,le,successfulSkips _ _ _ before,fetch,hit]

theorem orderedBucketTrace (s : LeafSource) (tags : TagBounds) (next last : Nat)
    (is : List Nat) (ok : ReadableRun s next last)
    (inside : ∀ i ∈ is, next ≤ i ∧ i ≤ last)
    (ordered : is.Pairwise (· < ·))
    (valid : ∀ i ∈ is, ∃ n, checkedLeaf tags i (nextWord s i) = .ok n) :
    (bucketWalk s tags true next is).actions = scanTrace next is := by
  induction is generalizing next with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨low,high⟩ := inside i (by simp)
    obtain ⟨n,accepted⟩ := valid i (by simp)
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp ordered
    have tail : ReadableRun s (i+1) last := fun j l u => ok j (by omega) u
    have bounds : ∀ j ∈ is, i+1 ≤ j ∧ j ≤ last :=
      fun j h => ⟨before j h,(inside j (by simp [h])).2⟩
    have remaining := ih (i+1) tail bounds rest (fun j h => valid j (by simp [h]))
    rw [bucketWalk]
    simp [readThrough s next i last ok low high,accepted,remaining,scanTrace]

#print axioms refusedBucket
#print axioms bucketRelease
#print axioms sparseBucket
#print axioms sameBucket
#print axioms scanLimits
#print axioms bucketPageEquivalent
#print axioms acceptedBucketPage
#print axioms bucketPageFailure
#print axioms selectedScanLimits
#print axioms readThrough
#print axioms orderedBucketTrace

end Ghost.SnapshotPages

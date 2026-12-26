import PageBuckets

namespace Ghost.SnapshotPages

-- Later tag-index hits may be interleaved in any order. If both tag
-- scans succeed and only these new positions are added, the selected
-- bucket and its continuation are identical at the earlier anchor.
theorem laterHits (count start limit : Nat) (early late added : List Nat)
    (same : late.Perm (early ++ added)) (after : ∀ j ∈ added, count ≤ j) :
    bucketPlan count start limit late = bucketPlan count start limit early := by
  let keep := fun j => decide (j < count ∧ start ≤ j)
  have none : added.filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i h
    have outside := after i h
    simp [keep,Nat.not_lt_of_le outside]
  have hits := same.filter keep
  rw [List.filter_append,none,List.append_nil] at hits
  have order := (sortedPerm (late.filter keep)).2.trans
    (hits.trans (sortedPerm (early.filter keep)).2.symm)
  have indices : bucketIndices count start late = bucketIndices count start early :=
    List.Perm.eq_of_sorted (fun _ _ _ _ => Nat.le_antisymm)
      (sortedHits _ _ _) (sortedHits _ _ _) order
  simp [bucketPlan,indices]

structure StableBefore (s t : LeafSource) (count : Nat) : Prop where
  point : ∀ i, i < count → s.point i = t.point i
  ordered : ∀ i, i < count → nextWord s i = nextWord t i

theorem stableFetch (s t : LeafSource) (count : Nat) (stable : StableBefore s t count)
    (active : Bool) (pos : Nat) (within : pos < count) :
    fetch s active pos = fetch t active pos := by
  simp [fetch,stable.point pos within,stable.ordered pos within]

theorem stableSkipped (s t : LeafSource) (count : Nat) (stable : StableBefore s t count)
    (pos : Nat) (within : pos < count) (js : List Nat) (before : ∀ j ∈ js, j < pos) :
    skipped s pos js = skipped t pos js := by
  induction js with
  | nil => exact stableFetch _ _ _ stable _ _ within
  | cons j js ih =>
    have earlier := Nat.lt_trans (before j (by simp)) within
    have tail := ih (fun k h => before k (by simp [h]))
    simp [skipped,tail,stable.ordered j earlier,stable.point pos within]

theorem stableSeek (s t : LeafSource) (count : Nat) (stable : StableBefore s t count)
    (active : Bool) (next pos : Nat) (within : pos < count) :
    seekBucket s active next pos = seekBucket t active next pos := by
  have before : ∀ j ∈ List.range' next (pos-next), j < pos :=
    fun j h => ((skipRange _ _ _).mp h).2
  simp [seekBucket,stableSkipped _ _ _ stable _ within _ before,
    stable.point pos within,stableFetch _ _ _ stable _ _ within]

theorem stableBucketWalk (s t : LeafSource) (count : Nat) (stable : StableBefore s t count)
    (tags : TagBounds) (active : Bool) (next : Nat) (is : List Nat)
    (bounded : ∀ i ∈ is, i < count) :
    bucketWalk s tags active next is = bucketWalk t tags active next is := by
  induction is generalizing active next with
  | nil => rfl
  | cons i is ih =>
    have eq := stableSeek _ _ _ stable active next i (bounded i (by simp))
    have tail := fun a n => ih a n (fun j h => bounded j (by simp [h]))
    rw [bucketWalk,bucketWalk]
    simp [eq,tail]

-- The trace counts logical iterator advances, point reads and releases.
-- It excludes work inside the database, such as caching and allocation.
theorem anchoredBucketRead (s t : LeafSource) (tags : TagBounds) (disk : Bool)
    (openError : Option Nat) (count start limit : Nat) (early late added : List Nat)
    (same : late.Perm (early ++ added)) (after : ∀ j ∈ added, count ≤ j)
    (stable : StableBefore s t count) :
    readBucket s tags disk openError (bucketPlan count start limit early).positions =
      readBucket t tags disk openError (bucketPlan count start limit late).positions := by
  rw [laterHits _ _ _ _ _ _ same after]
  have all : ∀ i ∈ (bucketPlan count start limit early).positions, i < count :=
    fun i h => (selectedHit _ _ _ _ _ h).2.1
  have walks := fun a n => stableBucketWalk _ _ _ stable tags a n _ all
  simp [readBucket,walks]

#print axioms laterHits
#print axioms stableFetch
#print axioms stableSkipped
#print axioms stableSeek
#print axioms stableBucketWalk
#print axioms anchoredBucketRead

end Ghost.SnapshotPages

import PageBucketRead

namespace Ghost.SnapshotPages

-- The Go sorting contract is a sorted permutation. A structural
-- definition permits kernel reduction on the recorded Go cases.
def placePosition (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j::js => if i ≤ j then i::j::js else j::placePosition i js

def orderPositions : List Nat → List Nat
  | [] => []
  | j::js => placePosition j (orderPositions js)

theorem placePerm (i : Nat) (is : List Nat) : (placePosition i is).Perm (i::is) := by
  induction is with
  | nil => exact List.Perm.refl _
  | cons j js ih =>
    rw [placePosition]
    split
    · exact List.Perm.refl _
    · exact (ih.cons j).trans (List.Perm.swap i j js)

theorem placeSorted (i : Nat) (is : List Nat) (sorted : is.Pairwise (· ≤ ·)) :
    (placePosition i is).Pairwise (· ≤ ·) := by
  induction is with
  | nil => simp [placePosition]
  | cons j js ih =>
    obtain ⟨least,tail⟩ := List.pairwise_cons.mp sorted
    rw [placePosition]
    split
    · rename_i small
      refine List.pairwise_cons.mpr ⟨?_,sorted⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | other
      · exact small
      · exact Nat.le_trans small (least _ other)
    · rename_i large
      refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
      intro k hk
      rcases List.mem_cons.mp ((placePerm i js).mem_iff.mp hk) with rfl | other
      · omega
      · exact least _ other

theorem sortedPerm (is : List Nat) :
    (orderPositions is).Pairwise (· ≤ ·) ∧ (orderPositions is).Perm is := by
  induction is with
  | nil => exact ⟨by simp [orderPositions], List.Perm.refl _⟩
  | cons i is ih =>
    exact ⟨placeSorted i _ ih.1,(placePerm i _).trans (ih.2.cons i)⟩

-- Input is the stream of index hits in the requested tag range after
-- all traversed levels pass the scan budget and report no error. Keep
-- duplicates. Sort the retained uint32 positions before applying the limit.
def bucketIndices (count start : Nat) (hits : List Nat) :=
  orderPositions (hits.filter (fun j => decide (j < count ∧ start ≤ j)))

structure BucketPlan where
  positions : List Nat
  more : Bool
  next : Nat
  deriving DecidableEq

-- Nonpositive Go limits map to zero. The Next field keeps uint32
-- arithmetic even when repeated index entries have the last position.
def clipBucket (is : List Nat) (limit : Nat) : BucketPlan :=
  if 0 < limit ∧ limit < is.length then
    let chosen := is.take limit
    ⟨chosen,true,(chosen.getLastD 0 + 1) % maxNotes⟩
  else ⟨is,false,0⟩

def bucketPlan (count start limit : Nat) (hits : List Nat) :=
  clipBucket (bucketIndices count start hits) limit

theorem sortedHits (count start : Nat) (hits : List Nat) :
    (bucketIndices count start hits).Pairwise (· ≤ ·) := by
  exact (sortedPerm _).1

theorem retainedHits (count start : Nat) (hits : List Nat) (i : Nat) :
    (bucketIndices count start hits).count i =
      (hits.filter (fun j => decide (j < count ∧ start ≤ j))).count i :=
  (sortedPerm _).2.count_eq i

theorem selectedHit (count start limit : Nat) (hits : List Nat) (i : Nat)
    (selected : i ∈ (bucketPlan count start limit hits).positions) :
    i ∈ hits ∧ i < count ∧ start ≤ i := by
  have kept : i ∈ bucketIndices count start hits := by
    unfold bucketPlan clipBucket at selected
    split at selected
    · exact List.mem_of_mem_take selected
    · exact selected
  unfold bucketIndices at kept
  rw [(sortedPerm _).2.mem_iff,List.mem_filter,decide_eq_true_eq] at kept
  exact kept

theorem selectedBits (count start limit : Nat) (hits : List Nat) (i : Nat)
    (cap : count ≤ maxNotes) (selected : i ∈ (bucketPlan count start limit hits).positions) :
    i < 2^32 ∧ i+1 < 2^64 := by
  have small := (selectedHit _ _ _ _ _ selected).2.1
  unfold maxNotes at cap
  omega

theorem selectedOrder (count start limit : Nat) (hits : List Nat) :
    (bucketPlan count start limit hits).positions.Pairwise (· ≤ ·) := by
  have sorted := sortedHits count start hits
  unfold bucketPlan clipBucket
  split
  · exact sorted.take
  · exact sorted

theorem atMostLast (is : List Nat) (ordered : is.Pairwise (· ≤ ·)) (d : Nat) :
    ∀ i ∈ is, i ≤ is.getLastD d := by
  induction is generalizing d with
  | nil => simp
  | cons j js ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    intro i hit
    rw [List.getLastD_cons]
    rcases List.mem_cons.mp hit with rfl | tail
    · have member : js.getLastD i ∈ i::js := List.getLastD_mem_cons
      rcases List.mem_cons.mp member with equal | other
      · exact Nat.le_of_eq equal.symm
      · exact first _ other
    · exact ih rest j _ tail

theorem clippedPrefix (is : List Nat) (limit : Nat) (cut : 0 < limit ∧ limit < is.length) :
    (clipBucket is limit).positions = is.take limit ∧
    (clipBucket is limit).more = true ∧
    (clipBucket is limit).next = (is[limit-1]'(by omega) + 1) % maxNotes := by
  have eq : (is.take limit).getLastD 0 = is[limit-1]'(by omega) := by
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,List.length_take,Nat.min_eq_left (Nat.le_of_lt cut.2)]
    rw [List.getElem?_eq_getElem (by simp [List.length_take]; omega)]
    simp
  simp only [clipBucket,if_pos cut,eq,true_and]

theorem finalBucket (is : List Nat) (limit : Nat) (full : limit = 0 ∨ is.length ≤ limit) :
    clipBucket is limit = ⟨is,false,0⟩ := by
  have no : ¬(0 < limit ∧ limit < is.length) := by omega
  simp [clipBucket,no]

theorem tagBits (a b c : UInt8) : tagNumber a b c < 2^24 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  apply Nat.or_lt_two_pow
  · apply Nat.or_lt_two_pow <;> rw [Nat.shiftLeft_eq] <;> omega
  · omega

theorem signedClipGuard (n : Nat) (limit : Int) :
    (0 < limit ∧ (n : Int) > limit) ↔ 0 < limit.toNat ∧ limit.toNat < n := by
  omega

theorem selectedLength (count start limit : Nat) (hits : List Nat) :
    (bucketPlan count start limit hits).positions.length ≤ hits.length := by
  have base : (bucketIndices count start hits).length ≤ hits.length := by
    unfold bucketIndices
    rw [(sortedPerm _).2.length_eq]
    exact List.length_filter_le _ _
  unfold bucketPlan clipBucket
  split
  · exact Nat.le_trans (List.length_take_le' _ _) base
  · exact base

theorem bucketArithmetic (count start limit : Nat) (hits : List Nat)
    (budget : hits.length ≤ bucketScanLimit) (cap : count ≤ maxNotes) :
    let is := (bucketPlan count start limit hits).positions
    let first := is.headD 0
    let last := is.getLastD 0
    first ≤ last ∧ last < 2^32 ∧ last+1 < 2^64 ∧ 4*is.length < 2^64 := by
  have length := selectedLength count start limit hits
  unfold bucketScanLimit at budget
  have sorted := selectedOrder count start limit hits
  have fit := fun i => selectedBits count start limit hits i cap
  dsimp only
  cases h : (bucketPlan count start limit hits).positions with
  | nil => decide
  | cons j js =>
    rw [h] at length sorted fit
    have order := atMostLast _ sorted 0 j (by simp)
    have entry : (j::js).getLastD 0 ∈ j::js := by
      rw [List.getLastD_cons]
      exact List.getLastD_mem_cons
    exact ⟨order,(fit _ entry).1,(fit _ entry).2,by omega⟩

#print axioms signedClipGuard
#print axioms selectedLength
#print axioms bucketArithmetic
#print axioms placePerm
#print axioms placeSorted
#print axioms sortedPerm
#print axioms sortedHits
#print axioms retainedHits
#print axioms selectedHit
#print axioms selectedBits
#print axioms selectedOrder
#print axioms atMostLast
#print axioms clippedPrefix
#print axioms finalBucket
#print axioms tagBits

end Ghost.SnapshotPages

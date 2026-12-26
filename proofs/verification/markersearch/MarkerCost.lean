import MarkerKinds

namespace Ghost.MarkerSearch
open Ghost.Quota

-- Every successful search splits according to the side of its answer.
-- This only uses the path actually observed, even for a list with gaps.
theorem splitAnswer (r : Reader) (fuel lo hi q : Nat) (live : lo < hi) (word : Typed r)
    (returnedCount : (search r maxHeight (fuel+1) lo hi).count = some q) :
    let a := search r maxHeight (fuel+1) lo hi
    let m := middle lo hi
    let left := search r maxHeight fuel lo m
    let right := search r maxHeight fuel (m+1) hi
    (a = add m 0 left ∧ left.count = some q ∧ q ≤ m) ∨
    (a = add m 1 right ∧ right.count = some q ∧ m < q) := by
  dsimp only
  rw [searchStep _ _ _ _ live word] at returnedCount ⊢
  have mid := midpoint live
  cases value : observe (r (middle lo hi)) with
  | none => simp [value,add,stopped] at returnedCount
  | some occupied =>
    cases occupied
    · simp only [value,add] at returnedCount
      exact .inl ⟨by simp [value],returnedCount,(resultBounds _ _ _ _ _ mid.1 returnedCount).2⟩
    · simp only [value,add] at returnedCount
      exact .inr ⟨by simp [value],returnedCount,(resultBounds _ _ _ _ _ mid.2 returnedCount).1⟩

-- A right turn charges a distinct position below q. A left turn
-- charges a distinct position from q up to (but excluding) hi.
theorem searchSpan (r : Reader) (fuel lo hi q : Nat) (le : lo ≤ hi) (word : Typed r)
    (result : (search r maxHeight fuel lo hi).count = some q) :
    let a := search r maxHeight fuel lo hi
    lo + a.fetched ≤ q ∧ q + a.positions.length ≤ hi + a.fetched := by
  induction fuel generalizing lo hi with
  | zero =>
    dsimp only
    rw [search] at result ⊢
    split at result
    · contradiction
    · next inactive =>
      rw [if_neg inactive]
      cases result
      simp [returned,le]
  | succ fuel ih =>
    dsimp only
    by_cases live : lo < hi
    · have mid := midpoint live
      rcases splitAnswer r fuel lo hi q live word result with ⟨left,val,_⟩ | ⟨right,val,_⟩
      · have tail := ih _ _ mid.1 val
        rw [left]
        simp only [add,List.length_cons]
        omega
      · have tail := ih (middle lo hi+1) hi mid.2 val
        rw [right]
        simp only [add,List.length_cons]
        omega
    · have same : lo = hi := by omega
      subst hi
      rw [finished] at result ⊢
      cases result
      simp [returned]

-- At a common pivot the elapsed costs cancel and it is never read
-- again. When the paths split, the old left subtree has at most
-- m-q absent cells and the new right one has at most q'-(m+1)
-- occupied cells. Charge all new probes in that subtree at once.
theorem pathCost (old now : Reader) (pay : Nat → Bool)
    (fuel lo hi q q' : Nat) (le : lo ≤ hi) (past : Typed old) (current : Typed now)
    (prior : (search old maxHeight fuel lo hi).count = some q)
    (result : (search now maxHeight fuel lo hi).count = some q') (forward : q ≤ q')
    (skip : ∀ i ∈ (search old maxHeight fuel lo hi).positions, pay i = false) :
    let a := search old maxHeight fuel lo hi
    let b := search now maxHeight fuel lo hi
    (b.positions.filter pay).length + q + a.positions.length + b.fetched ≤
      q' + b.positions.length + a.fetched := by
  induction fuel generalizing lo hi with
  | zero =>
    by_cases live : lo < hi
    · simp [search,live,stopped] at prior
    · simp [search,live,returned,forward]
  | succ fuel ih =>
    dsimp only
    by_cases live : lo < hi
    · have mid := midpoint live
      rcases splitAnswer old fuel lo hi q live past prior with ⟨left,val,_⟩ | ⟨right,val,large⟩
      · rw [left] at skip ⊢
        simp only [add,List.forall_mem_cons] at skip
        rcases splitAnswer now fuel lo hi q' live current result with ⟨low,res,_⟩ | ⟨high,res,_⟩
        · have tail := ih _ _ mid.1 val res skip.2
          rw [low]
          simp only [add,List.filter_cons,skip.1,Bool.false_eq_true,if_false,List.length_cons]
          omega
        · have boundsOld := searchSpan _ _ _ _ _ mid.1 past val
          have boundsNew := searchSpan now fuel (middle lo hi+1) hi q' mid.2 current res
          have size := List.length_filter_le pay (search now maxHeight fuel (middle lo hi+1) hi).positions
          rw [high]
          simp only [add,List.filter_cons,skip.1,Bool.false_eq_true,if_false,List.length_cons]
          omega
      · rw [right] at skip ⊢
        simp only [add,List.forall_mem_cons] at skip
        rcases splitAnswer now fuel lo hi q' live current result with ⟨_,_,small⟩ | ⟨high,res,_⟩
        · omega
        · have tail := ih (middle lo hi+1) hi mid.2 val res skip.2
          rw [high]
          simp only [add,List.filter_cons,skip.1,Bool.false_eq_true,if_false,List.length_cons]
          omega
    · simp [search,live,returned,forward]

-- Progress need not assume a dense list. A left turn below the end
-- would contradict either a retained true probe or a committed write.
theorem advance (old now : Reader) (h : Hint) (seen : List Nat) (fuel lo hi q : Nat)
    (past : Typed old) (current : Typed now) (commit : Updated old now h seen)
    (path : Follows old h seen fuel lo hi) (bound : h.after ≤ hi)
    (result : (search now maxHeight fuel lo hi).count = some q) :
    h.after ≤ q := by
  induction fuel generalizing lo hi with
  | zero =>
    rw [search] at result
    split at result
    · contradiction
    · cases result; omega
  | succ fuel ih =>
    by_cases live : lo < hi
    · have mid := midpoint live
      obtain ⟨member,earlier,left,right⟩ := pathStep old h seen fuel lo hi past live path
      have occupied : middle lo hi < h.after → observe (now (middle lo hi)) = some true := by
        intro under
        by_cases prior : middle lo hi < h.first
        · have shared : previous h lo hi = true := by
            have order := commit.ordered
            simp only [previous,decide_eq_true_eq]; omega
          have untouched : written h (middle lo hi) = false := by
            simp only [written,decide_eq_false_iff_not]; omega
          rw [commit.retained _ (member.mpr shared) untouched,earlier shared]
          simp [prior]
        · apply commit.writes
          simp only [written,decide_eq_true_eq]; omega
      rw [searchStep _ _ _ _ live current] at result
      dsimp only at result
      cases answer : observe (now (middle lo hi)) with
      | none => simp [answer,add,stopped] at result
      | some hit =>
        cases hit
        · simp only [answer,add] at result
          have upper : h.after ≤ middle lo hi := by
            apply Nat.le_of_not_lt
            intro below
            rw [occupied below] at answer
            contradiction
          exact ih _ _ left upper result
        · simp only [answer,add] at result
          exact ih _ _ right bound result
    · rw [search,if_neg live] at result
      cases result; omega

-- A series begins cold on one index. Only successful markerCount calls
-- contribute. The surrounding slot checks and writes are separate.
inductive Series (index fuel cap startCount : Nat) : Reader → Nat → Nat → Prop where
  | first {r} (word : Typed r)
    (count : (search r maxHeight fuel 0 cap).count = some startCount) :
    Series index fuel cap startCount r startCount (markerCount index cold r fuel cap).physical.length
  | more {old now h q cost}
    (earlier : Series index fuel cap startCount old h.first cost)
    (word : Typed now) (active : bypass h index = false) (limit : h.after ≤ cap)
    (commit : Updated old now h (search old maxHeight fuel 0 cap).positions)
    (result : (search now maxHeight fuel 0 cap).count = some q) :
    Series index fuel cap startCount now q (cost + (markerCount index h now fuel cap).physical.length)

-- Extend a series by the placements of an actual successful block.
-- Its next search may reveal arbitrary earlier gaps beyond the writes.
theorem appendSeries {index fuel cap startCount q cost : Nat} (store : Lists)
    (number n result : Nat) (ordinary : index < maxHeight) (pos : q < cap)
    (word : typedLists store) (width : number ≤ maxHeight)
    (earlier : Series index fuel cap startCount (store index) q cost)
    (ok : (search (applied store number (placements cap ⟨index,q⟩ (n+1)) index)
      maxHeight fuel 0 cap).count = some result) :
    let s := Address.mk index q
    let rows := placements cap s (n+1)
    let now := applied store number rows index
    Series index fuel cap startCount now result
      (cost + (markerCount index (remember s rows) now fuel cap).physical.length) := by
  obtain ⟨same,active,limit,update⟩ := writeView store number cap n ⟨index,q⟩
    (search (store index) maxHeight fuel 0 cap).positions pos ordinary
  dsimp only at same active limit update ⊢
  refine .more ?_ (typedWrites _ _ _ word width _) active limit update ok
  rw [same]
  exact earlier

theorem amortized {index fuel cap startCount q cost : Nat} {r : Reader}
    (run : Series index fuel cap startCount r q cost) :
    let a := search r maxHeight fuel 0 cap
    Typed r ∧ a.count = some q ∧
    cost + a.fetched ≤ q + a.positions.length ∧
    cost + startCount + a.fetched ≤ q + a.positions.length + fuel := by
  induction run with
  | @first r word count =>
    have span := searchSpan r fuel 0 cap startCount (Nat.zero_le _) word count
    have bound := alwaysBounded r maxHeight fuel 0 cap
    refine ⟨word,count,?_⟩
    rw [freshAttempt]
    dsimp only [original]
    omega
  | @more old now h q cost _ word active limit commit result ih =>
    obtain ⟨past,prior,previousCost,relativeCost⟩ := ih
    have progress := advance old now h _ fuel 0 cap q past word commit
      (initial old h fuel cap prior) limit result
    let seen := (search old maxHeight fuel 0 cap).positions
    have free : ∀ i ∈ seen, fresh seen h i = false := by
      intro i oldProbe
      simp [fresh,oldProbe]
    have increment := pathCost old now (fresh seen h) fuel 0 cap h.first q (Nat.zero_le _)
      past word prior result (Nat.le_trans commit.ordered progress) free
    refine ⟨word,result,?_⟩
    rw [probeOrder _ _ _ _ _ _ active past word prior commit]
    dsimp only [filtered]
    unfold seen at increment
    omega

theorem seriesBound {index fuel cap startCount q cost : Nat} {r : Reader}
    (run : Series index fuel cap startCount r q cost) :
    cost ≤ q + fuel ∧ cost + startCount ≤ q + 2 * fuel := by
  have charge := amortized run
  have bound := alwaysBounded r maxHeight fuel 0 cap
  omega

theorem productionBound {index startCount q cost : Nat} {r : Reader}
    (run : Series index probes capacity startCount r q cost) :
    cost ≤ q + 33 ∧ cost ≤ (q - startCount) + 66 := by
  have limits := seriesBound run
  have depth := production.2.1
  omega

#print axioms splitAnswer
#print axioms searchSpan
#print axioms pathCost
#print axioms advance
#print axioms appendSeries
#print axioms amortized
#print axioms seriesBound
#print axioms productionBound

end Ghost.MarkerSearch

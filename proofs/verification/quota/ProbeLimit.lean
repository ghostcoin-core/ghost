import SnapshotCount

namespace Ghost.Quota

-- Extra fuel cannot affect the probes or the outcome, even when the stored
-- history is inconsistent or a read fails. Correct counts need Prefix.
theorem stableFuel (read : Reader) (height lo hi fuel extra : Nat)
    (ordered : lo ≤ hi) (short : hi-lo < 2^fuel) :
    search read height (fuel+extra) lo hi = search read height fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero =>
    rw [Nat.pow_zero] at short
    have eq : lo = hi := by omega
    rw [eq,finished,finished]
  | succ k ih =>
    by_cases live : lo < hi
    · have mid := midpoint live
      have small := halves live short
      have left := ih lo (middle lo hi) mid.1 small.1
      have right := ih (middle lo hi+1) hi mid.2 small.2
      rw [Nat.succ_add,search,search]
      simp only [left,right]
    · have eq : lo = hi := by omega
      rw [eq,finished,finished]

theorem unlimited (read : Reader) (height extra : Nat) :
    search read height (33+extra) 0 capacity = countAt read height :=
  stableFuel read height 0 capacity 33 extra (Nat.zero_le _) (by decide)

theorem uniqueProbe (read : Reader) (height lo hi fuel : Nat) :
    (search read height fuel lo hi).positions.Nodup := by
  induction fuel generalizing lo hi with
  | zero => simp [search]; split <;> simp [returned,stopped]
  | succ k ih =>
    let i := middle lo hi
    have left : i ∉ (search read height k lo i).positions := by
      intro mem
      have := (alwaysBounded read height k lo i).2.2 _ mem
      omega
    have right : i ∉ (search read height k (i+1) hi).positions := by
      intro mem
      have := (alwaysBounded read height k (i+1) hi).2.2 _ mem
      omega
    rw [search]
    split
    · dsimp only
      split
      · simp [add,stopped]
      · exact List.nodup_cons.mpr ⟨left,ih _ _⟩
      · split
        · exact List.nodup_cons.mpr ⟨right,ih _ _⟩
        · exact List.nodup_cons.mpr ⟨left,ih _ _⟩
    · simp [returned]

end Ghost.Quota

#print axioms Ghost.Quota.stableFuel
#print axioms Ghost.Quota.unlimited
#print axioms Ghost.Quota.uniqueProbe

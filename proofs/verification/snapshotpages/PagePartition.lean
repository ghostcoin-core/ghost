import PageLayout

namespace Ghost.SnapshotPages

-- Fuel bounds the number of calls. Every live iteration consumes at least
-- one page, so the loop started with n units cannot run out early.
def plan : Nat → Nat → Nat → List Request
  | 0, _, _ => []
  | _ + 1, _, 0 => []
  | fuel + 1, start, left + 1 =>
      let q := request start (left + 1)
      q :: plan fuel (start + q.size) (left + 1 - q.size)

def calls (n : Nat) := plan n 0 n

def visits (n : Nat) := (calls n).flatMap Request.indices

theorem progress (start left : Nat) (live : 0 < left) :
    0 < (request start left).size ∧ (request start left).size ≤ left ∧
    (request start left).first = start := by
  dsimp [request, width]
  split <;> simp <;> omega

-- This predicate distinguishes the fixed shape of PageSet from the local
-- one-page path. In particular a single-page small tree still uses PageSet.
def legal (n : Nat) (q : Request) : Prop :=
  0 < q.size ∧ q.first + q.size ≤ n ∧
  match q.method with
  | .pageSet => if n ≤ width then q.first = 0 ∧ q.size = n else q.size = width
  | .single => width ≤ q.first ∧ n - q.first < width ∧ q.size = 1

theorem stepShape (start left : Nat) (live : 0 < left)
    (aligned : start = 0 ∨ width ≤ start) :
    legal (start + left) (request start left) ∧
    (width ≤ start + (request start left).size ∨ (request start left).size = left) := by
  unfold request legal
  dsimp [width] at *
  split <;> simp
  · omega
  · split <;> omega

theorem allLegal (fuel start left : Nat) (enough : left ≤ fuel)
    (aligned : start = 0 ∨ width ≤ start) :
    ∀ q ∈ plan fuel start left, legal (start + left) q := by
  induction fuel generalizing start left with
  | zero => simp [plan]
  | succ fuel ih =>
    cases left with
    | zero => simp [plan]
    | succ k =>
      have hp := progress start (k+1) (by omega)
      have hs := stepShape start (k+1) (by omega) aligned
      intro q h
      simp only [plan, List.mem_cons] at h
      rcases h with rfl | tail
      · exact hs.1
      · by_cases finished : k+1 - (request start (k+1)).size = 0
        · rw [finished] at tail
          cases fuel <;> simp [plan] at tail
        have hq := ih (start + (request start (k+1)).size) (k+1 - (request start (k+1)).size)
          (by omega) (Or.inr (by omega)) q tail
        rwa [show start + (request start (k+1)).size + (k+1 - (request start (k+1)).size) =
          start + (k+1) by omega] at hq

theorem legalCalls (n : Nat) : ∀ q ∈ calls n, legal n q := by
  simpa [calls] using allLegal n 0 n (by omega) (Or.inl rfl)

theorem planRange (fuel start left : Nat) (enough : left ≤ fuel) :
    (plan fuel start left).flatMap Request.indices = List.range' start left := by
  induction fuel generalizing start left with
  | zero =>
    have h : left = 0 := by omega
    simp [plan, h]
  | succ fuel ih =>
    cases left with
    | zero => simp [plan]
    | succ k =>
      obtain ⟨pos, bound, first⟩ := progress start (k+1) (by omega)
      rw [plan, List.flatMap_cons, ih _ _ (by omega)]
      unfold Request.indices
      rw [first, List.range'_append_1, Nat.add_sub_of_le bound]

theorem orderedCover (n : Nat) : visits n = List.range n := by
  rw [visits, calls, planRange _ _ _ (by omega), List.range_eq_range']

theorem readsOnce (n : Nat) : (visits n).Nodup ∧ (visits n).length = n := by
  rw [orderedCover]
  exact ⟨List.nodup_range, List.length_range⟩

theorem pageIndexFits (n i : Nat) (cap : n ≤ 2^depth / pageLeaves) (hit : i ∈ visits n) :
    i < 2^32 ∧ i * pageLeaves + pageLeaves ≤ 2^32 := by
  rw [orderedCover, List.mem_range] at hit
  unfold depth pageLeaves at *
  omega

theorem replyFields (kind tree start i : Nat) (r : Reply) :
    pageOK kind tree start i r = true ↔
      r.page = start + i ∧ r.kind = kind ∧ r.tree = tree ∧ r.filled = r.entries := by
  simp [pageOK, and_assoc]

-- Previous reader. For a final short set the old starting page was
-- min(start,n-width). Repeated assignments overwrite the same page.
def oldLoop : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, n, start =>
    if start < n then
      List.range' (min start (n - width)) (min n width) ++ oldLoop fuel n (start + width)
    else []

def oldVisits (n : Nat) := oldLoop n n 0

theorem oldCovers (fuel n start i : Nat) (enough : n - start ≤ fuel)
    (lo : start ≤ i) (hi : i < n) : i ∈ oldLoop fuel n start := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    rw [oldLoop, if_pos (by omega), List.mem_append]
    by_cases early : i < start + width
    · left
      rw [List.mem_range']
      refine ⟨i - min start (n-width), ?_, ?_⟩ <;> unfold width at * <;> omega
    · right
      apply ih <;> unfold width at * <;> omega

theorem oldBound (fuel n start : Nat) (enough : n - start ≤ fuel) :
    n - start ≤ (oldLoop fuel n start).length ∧
    (oldLoop fuel n start).length ≤ n - start + (width - 1) := by
  induction fuel generalizing start with
  | zero => simp [oldLoop]; omega
  | succ fuel ih =>
    rw [oldLoop]
    split
    · rename_i lt
      rw [List.length_append, List.length_range']
      by_cases last : n ≤ start + width
      · have done : oldLoop fuel n (start + width) = [] := by
          cases fuel <;> simp [oldLoop, Nat.not_lt.mpr last]
        rw [done, List.length_nil]
        unfold width at *
        omega
      · have h := ih (start + width) (by unfold width at *; omega)
        unfold width at *
        omega
    · simp; omega

theorem savedPages (n : Nat) :
    (visits n).length ≤ (oldVisits n).length ∧
    (oldVisits n).length ≤ (visits n).length + 7 := by
  rw [(readsOnce n).2]
  simpa [oldVisits, width] using oldBound n n 0 (by omega)

#print axioms progress
#print axioms stepShape
#print axioms allLegal
#print axioms legalCalls
#print axioms planRange
#print axioms orderedCover
#print axioms readsOnce
#print axioms pageIndexFits
#print axioms replyFields
#print axioms oldCovers
#print axioms oldBound
#print axioms savedPages

end Ghost.SnapshotPages

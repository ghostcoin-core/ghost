import ExactAmounts

namespace Ghost.Amounts

abbrev Payments := List (Nat × Nat)

def payouts (xs : Payments) := (xs.map Prod.fst).sum
def charges (xs : Payments) := (xs.map Prod.snd).sum

/-- One prescribed list of payments and fees. Each link is witnessed
    separately. Here the link is the amount, not the coin identity. -/
inductive Schedule : Nat → Payments → Nat → Prop
  | stop {input} (w : input < 2^96) : Schedule input [] input
  | next {input change pay fee xs left} (step : Possible input ⟨pay,change,fee⟩)
      (rest : Schedule change xs left) : Schedule input ((pay,fee)::xs) left

variable {n left : Nat} {xs : Payments}

theorem width (h : Schedule n xs left) : n < 2^96 ∧ left < 2^96 := by
  induction h with
  | stop w => exact ⟨w,w⟩
  | next first _ ih => exact ⟨((exactRange ..).mp first).1,ih.2⟩

theorem erase (h : Schedule n xs left) : Sequence n (payouts xs) (charges xs) left := by
  induction h with
  | stop => exact .empty _
  | @next input change pay fee ys endValue step _ ih =>
    obtain ⟨p,t,h,a,b,c,d⟩ := step
    rw [← show amount (hidden t 984) = change from c] at ih
    have result := Sequence.step h ih
    rw [a,b,d] at result
    simp only [payouts,charges,List.map_cons,List.sum_cons] at result ⊢
    exact result

theorem build (w : n < 2^96) (fits : n = payouts xs + left + charges xs) :
    Schedule n xs left := by
  induction xs generalizing n with
  | nil =>
    simp [payouts,charges] at fits
    rw [fits] at w ⊢
    exact .stop w
  | cons x xs ih =>
    obtain ⟨pay,fee⟩ := x
    have eq : n = (pay + payouts xs) + left + (fee + charges xs) := by
      simpa only [payouts,charges,List.map_cons,List.sum_cons] using fits
    have bound : payouts xs + left + charges xs < 2^96 := by omega
    refine .next ?_ (ih bound rfl)
    rw [exactRange]
    exact ⟨w,show n = pay + (payouts xs + left + charges xs) + fee by omega⟩

theorem exactSchedule (n : Nat) (xs : Payments) (left : Nat) :
    Schedule n xs left ↔ n < 2^96 ∧ n = payouts xs + left + charges xs :=
  ⟨fun h => ⟨(width h).1,sequenceConservation (erase h)⟩,fun h => build h.1 h.2⟩

theorem affordable (n : Nat) (xs : Payments) :
    (∃ left, Schedule n xs left) ↔ n < 2^96 ∧ payouts xs + charges xs ≤ n := by
  simp only [exactSchedule]
  constructor
  · rintro ⟨left,a,b⟩
    omega
  · rintro ⟨a,b⟩
    exact ⟨n-(payouts xs+charges xs),a,by omega⟩

theorem uniqueEnding {right} (a : Schedule n xs left) (b : Schedule n xs right) :
    left = right := by
  rw [exactSchedule] at a b
  omega

theorem splitAt (n left : Nat) (xs ys : Payments) :
    Schedule n (xs ++ ys) left ↔ ∃ middle, Schedule n xs middle ∧ Schedule middle ys left := by
  simp only [exactSchedule,payouts,charges,List.map_append,List.sum_append_nat]
  constructor
  · rintro ⟨w,e⟩
    exact ⟨(ys.map Prod.fst).sum + left + (ys.map Prod.snd).sum,⟨w,by omega⟩,by omega,rfl⟩
  · rintro ⟨m,⟨w,e⟩,_,g⟩
    exact ⟨w,by omega⟩

theorem sameSum {x y : List Nat} (h : x.Perm y) : x.sum = y.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem reorder {ys : Payments} (same : xs.Perm ys) (h : Schedule n xs left) :
    Schedule n ys left := by
  have a := sameSum (same.map Prod.fst)
  have b := sameSum (same.map Prod.snd)
  simpa only [exactSchedule,payouts,charges,← a,← b] using h

theorem exactExhaustion (h : Schedule n xs 0) {ys : Payments}
    (spent : 0 < payouts ys + charges ys) : ¬Schedule n (xs ++ ys) left := by
  intro attempted
  obtain ⟨middle,first,last⟩ := (splitAt ..).mp attempted
  have eq := uniqueEnding first h
  rw [exactSchedule] at last
  omega

end Ghost.Amounts

#print axioms Ghost.Amounts.width
#print axioms Ghost.Amounts.erase
#print axioms Ghost.Amounts.build
#print axioms Ghost.Amounts.exactSchedule
#print axioms Ghost.Amounts.affordable
#print axioms Ghost.Amounts.uniqueEnding
#print axioms Ghost.Amounts.splitAt
#print axioms Ghost.Amounts.sameSum
#print axioms Ghost.Amounts.reorder
#print axioms Ghost.Amounts.exactExhaustion

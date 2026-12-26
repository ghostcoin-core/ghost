import PlanSearch

namespace Ghost.RestorePlan

/-- Across the probe slots, matching non-excluded hints are present exactly for
    an initial segment. Positions may vary from one response to the next. -/
def Contiguous (ask : Ask) (count : Nat) : Prop :=
  ∀ slot n, slot < probes → n ≤ lastDouble → ((ask slot n).isSome = true ↔ n < count)

def Classified (count : Nat) : Outcome → Prop
  | .nothing => count = 0
  | .found n _ => count = n+1 ∧ n ≤ maxHops
  | .beyond => lastDouble < count

theorem halfComplete {ask : Ask} {count : Nat} (source : Contiguous ask count)
    (fuel slot lo pos hi : Nat) (budget : slot + fuel < probes)
    (left : lo < count) (right : count ≤ hi) (bound : hi ≤ lastDouble) (span : hi-lo ≤ 2^fuel) :
    Classified count (halve ask fuel slot lo pos hi).outcome := by
  induction fuel generalizing slot lo pos hi with
  | zero =>
    simp only [halve,Classified]
    unfold lastDouble at bound
    unfold maxHops
    omega
  | succ k ih =>
    rw [halve]
    by_cases active : halfTest lo hi
    · simp only [if_pos active]
      have ⟨_,mid⟩ := midpoint lo hi active
      have limit := Nat.le_trans (Nat.le_of_lt mid) bound
      have ⟨lower,upper⟩ := halfWidth lo hi k active span
      have found := source slot (middle lo hi) (by omega) limit
      cases h : ask slot (middle lo hi) with
      | none =>
        have miss : count ≤ middle lo hi := by simp [h] at found; exact found
        exact ih (slot+1) lo pos _ (by omega) left miss limit upper
      | some next =>
        have hit : middle lo hi < count := found.mp (by simp [h])
        exact ih (slot+1) _ next hi (by omega) hit right bound lower
    · simp only [if_neg active,Classified]
      unfold halfTest at active
      unfold lastDouble at bound
      unfold maxHops
      omega

theorem doubleComplete {ask : Ask} {count : Nat} (source : Contiguous ask count)
    (fuel slot lo pos next : Nat) (budget : slot + fuel + (hopBits-1) < probes)
    (left : lo < count) (align : Aligned lo next) (span : next * 2^fuel = 2048) :
    Classified count (doubling ask fuel slot lo pos next).outcome := by
  induction fuel generalizing slot lo pos next with
  | zero =>
    simp only [doubling,Classified]
    unfold Aligned at align
    unfold lastDouble
    omega
  | succ k ih =>
    have ⟨active,_,width,linked,size⟩ := doublingStep align span
    rw [doubling]
    simp only [if_pos active]
    have found := source slot next (by omega) active
    cases h : ask slot next with
    | none =>
      have miss : count ≤ next := by simp [h] at found; exact found
      exact halfComplete source _ (slot+1) lo pos next (by omega) left miss active width
    | some p =>
      have hit : next < count := found.mp (by simp [h])
      exact ih (slot+1) _ p _ (by omega) hit linked size

theorem complete {ask : Ask} {count : Nat} (source : Contiguous ask count) :
    Classified count (search ask).outcome := by
  have first := source 0 0 (by decide) (by decide)
  unfold search
  cases h : ask 0 0 with
  | none =>
    have empty : count = 0 := by simp [h] at first; omega
    exact empty
  | some p =>
    have hit : 0 < count := first.mp (by simp [h])
    exact doubleComplete source (hopBits+1) 1 0 p 1 (by decide) hit (Or.inl ⟨rfl,rfl⟩) (by decide)

theorem highest {ask : Ask} {count : Nat} (source : Contiguous ask count)
    (existsCoin : 0 < count) (supported : count ≤ lastDouble) :
    ∃ p, (search ask).outcome = .found (count-1) p ∧
      ∃ slot, slot < probes ∧ ask slot (count-1) = some p := by
  have exactOutcome := complete source
  cases h : (search ask).outcome with
  | nothing => rw [h] at exactOutcome; simp [Classified] at exactOutcome; omega
  | beyond => rw [h] at exactOutcome; unfold Classified at exactOutcome; omega
  | found n p =>
    rw [h] at exactOutcome
    obtain ⟨slot,used,_,_,reply⟩ := selectedProbe h
    unfold Classified at exactOutcome
    rw [show count-1 = n by omega]
    exact ⟨p,rfl,slot,used,reply⟩

theorem outside {ask : Ask} {count : Nat} (source : Contiguous ask count) :
    ((search ask).outcome = .nothing ↔ count = 0) ∧
    ((search ask).outcome = .beyond ↔ 1024 < count) := by
  have exactOutcome := complete source
  cases h : (search ask).outcome <;> rw [h] at exactOutcome <;>
    simp [Classified,lastDouble,maxHops] at * <;> omega

#print axioms halfComplete
#print axioms doubleComplete
#print axioms complete
#print axioms highest
#print axioms outside

end Ghost.RestorePlan

import PlanSearch

namespace Ghost.RestorePlan

theorem noWrap (next : Nat) (test : doubleTest next) : advance next ≤ 2048 ∧ advance next < 2^64 := by
  unfold doubleTest lastDouble at test
  unfold advance
  omega

theorem halfWindow (ask : Ask) (fuel slot lo pos hi : Nat) (range : lo < hi) :
    ∃ n p, (halve ask fuel slot lo pos hi).outcome = .found n p ∧ lo ≤ n ∧ n < hi := by
  induction fuel generalizing slot lo pos hi with
  | zero => exact ⟨lo,pos,rfl,Nat.le_refl _,range⟩
  | succ k ih =>
    rw [halve]
    by_cases active : halfTest lo hi
    · simp only [if_pos active]
      have ⟨left,right⟩ := midpoint lo hi active
      cases h : ask slot (middle lo hi) with
      | none =>
        obtain ⟨n,p,out,lower,upper⟩ := ih (slot+1) lo pos _ left
        exact ⟨n,p,out,lower,Nat.lt_trans upper right⟩
      | some p =>
        obtain ⟨n,q,out,lower,upper⟩ := ih (slot+1) _ p hi right
        exact ⟨n,q,out,Nat.le_trans (Nat.le_of_lt left) lower,upper⟩
    · simp only [if_neg active]
      exact ⟨lo,pos,rfl,Nat.le_refl _,range⟩

theorem doubleWindow (ask : Ask) (fuel slot lo pos next : Nat) (range : lo < next) :
    let o := (doubling ask fuel slot lo pos next).outcome
    o = .beyond ∨ ∃ n p, o = .found n p ∧ lo ≤ n ∧ n < lastDouble := by
  induction fuel generalizing slot lo pos next with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [doubling]
    by_cases active : doubleTest next
    · simp only [if_pos active]
      cases h : ask slot next with
      | none =>
        obtain ⟨n,p,out,lower,upper⟩ := halfWindow ask (hopBits-1) (slot+1) lo pos next range
        exact Or.inr ⟨n,p,out,lower,Nat.lt_of_lt_of_le upper active⟩
      | some p =>
        have growth : next < advance next := by unfold advance; omega
        rcases ih (slot+1) _ p _ growth with beyond|⟨n,q,out,lower,upper⟩
        · exact Or.inl beyond
        · exact Or.inr ⟨n,q,out,Nat.le_trans (Nat.le_of_lt range) lower,upper⟩
    · simp only [if_neg active]
      exact Or.inl trivial

theorem foundBound {ask : Ask} {n p : Nat} (found : (search ask).outcome = .found n p) : n ≤ maxHops := by
  unfold search at found
  cases h : ask 0 0 with
  | none => simp [h,Search.add] at found
  | some pos =>
    simp [h,Search.add] at found
    rcases doubleWindow ask (hopBits+1) 1 0 pos 1 (by decide) with beyond|⟨m,q,out,_,upper⟩
    · rw [found] at beyond
      contradiction
    · rw [found] at out
      simp at out
      exact out.1.symm ▸ Nat.le_of_lt_succ upper

#print axioms noWrap
#print axioms halfWindow
#print axioms doubleWindow
#print axioms foundBound

end Ghost.RestorePlan

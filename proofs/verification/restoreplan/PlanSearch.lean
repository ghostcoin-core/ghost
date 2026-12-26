import ExtractedPlan

namespace Ghost.RestorePlan

/-- The extra finished bit records whether a finite recursion reached the source
    loop's exit condition. The proofs below rule out fuel exhaustion. -/
def halve (ask : Ask) : Nat → Nat → Nat → Nat → Nat → Search
  | 0, _, lo, pos, hi => ⟨[],.found lo pos,decide (¬halfTest lo hi)⟩
  | fuel+1, slot, lo, pos, hi =>
    if halfTest lo hi then
      let mid := middle lo hi
      let answer := ask slot mid
      let tail := match answer with
        | some p => halve ask fuel (slot+1) mid p hi
        | none => halve ask fuel (slot+1) lo pos mid
      tail.add mid answer
    else ⟨[],.found lo pos,true⟩

def doubling (ask : Ask) : Nat → Nat → Nat → Nat → Nat → Search
  | 0, _, _, _, next => ⟨[],.beyond,decide (¬doubleTest next)⟩
  | fuel+1, slot, lo, pos, next =>
    if doubleTest next then
      let answer := ask slot next
      let tail := match answer with
        | some p => doubling ask fuel (slot+1) next p (advance next)
        | none => halve ask (hopBits-1) (slot+1) lo pos next
      tail.add next answer
    else ⟨[],.beyond,true⟩

def search (ask : Ask) : Search :=
  let first := ask 0 0
  let tail : Search := match first with
    | none => ⟨[],.nothing,true⟩
    | some pos => doubling ask (hopBits+1) 1 0 pos 1
  tail.add 0 first

structure Path (ask : Ask) (slot budget : Nat) (start : Option (Nat × Nat)) (r : Search) : Prop where
  done : r.finished = true
  short : r.steps.length ≤ budget
  linked : ∀ j q, r.steps[j]? = some q → q.number ≤ lastDouble ∧ q.position = ask (slot+j) q.number
  origin : ∀ n p, r.outcome = .found n p → start = some (n,p) ∨ ⟨n,some p⟩ ∈ r.steps

theorem prepend {ask : Ask} {slot budget n : Nat} {old new : Option (Nat × Nat)} {tail : Search}
    (safe : Path ask (slot+1) budget new tail) (bound : n ≤ lastDouble)
    (start : new = old ∨ ∃ p, new = some (n,p) ∧ ask slot n = some p) :
    Path ask slot (budget+1) old (tail.add n (ask slot n)) := by
  constructor
  · exact safe.done
  · exact Nat.succ_le_succ safe.short
  · intro j q h
    cases j with
    | zero =>
      simp [Search.add] at h
      subst q
      exact ⟨bound,rfl⟩
    | succ j =>
      have link := safe.linked j q h
      rw [show slot + (j+1) = slot + 1 + j by omega]
      exact link
  · intro m p h
    rcases safe.origin m p h with a | b
    · rcases start with rfl | ⟨z,b,c⟩
      · exact Or.inl a
      · rw [b] at a
        simp at a
        obtain ⟨rfl,rfl⟩ := a
        exact Or.inr (List.mem_cons.mpr (Or.inl (by rw [c])))
    · exact Or.inr (List.mem_cons.mpr (Or.inr b))

theorem midpoint (lo hi : Nat) (active : halfTest lo hi) :
    lo < middle lo hi ∧ middle lo hi < hi := by
  unfold halfTest at active
  unfold middle
  omega

theorem halfWidth (lo hi k : Nat) (active : halfTest lo hi) (span : hi - lo ≤ 2^(k+1)) :
    hi - middle lo hi ≤ 2^k ∧ middle lo hi - lo ≤ 2^k := by
  unfold halfTest at active
  rw [Nat.pow_succ] at span
  unfold middle
  omega

theorem halfSafe (ask : Ask) (fuel slot lo pos hi : Nat)
    (range : lo < hi) (bound : hi ≤ lastDouble) (span : hi - lo ≤ 2^fuel) :
    Path ask slot fuel (some (lo,pos)) (halve ask fuel slot lo pos hi) := by
  induction fuel generalizing slot lo pos hi with
  | zero =>
    have done : ¬halfTest lo hi := Nat.not_lt.mpr span
    simp only [halve, decide_eq_true done]
    exact ⟨rfl, Nat.le_refl 0, by simp, by simp⟩
  | succ k ih =>
    rw [halve]
    by_cases active : halfTest lo hi
    · simp only [if_pos active]
      have ⟨left,right⟩ := midpoint lo hi active
      have ⟨lower,upper⟩ := halfWidth lo hi k active span
      have midBound := Nat.le_trans (Nat.le_of_lt right) bound
      cases h : ask slot (middle lo hi) with
      | none =>
        have tail := ih (slot+1) lo pos _ left midBound upper
        simpa only [h] using prepend (old := some (lo,pos)) tail midBound (Or.inl rfl)
      | some p =>
        have tail := ih (slot+1) _ p hi right bound lower
        simpa only [h] using prepend (old := some (lo,pos)) tail midBound (Or.inr ⟨p,rfl,h⟩)
    · simp only [if_neg active]
      exact ⟨rfl,Nat.zero_le _,by simp,by simp⟩


def Aligned (lo next : Nat) := lo = 0 ∧ next = 1 ∨ 0 < lo ∧ next = 2*lo

theorem doublingStep {lo next k : Nat} (align : Aligned lo next) (span : next * 2^(k+1) = 2048) :
    doubleTest next ∧ lo < next ∧ next - lo ≤ 2^(hopBits-1) ∧
      Aligned next (advance next) ∧ advance next * 2^k = 2048 := by
  have p : 1 ≤ 2^k := Nat.two_pow_pos k
  rw [Nat.pow_succ,← Nat.mul_assoc] at span
  have n := Nat.mul_le_mul_left next p
  unfold Aligned at *
  unfold doubleTest advance lastDouble hopBits
  rw [Nat.mul_right_comm next 2 (2^k)]
  omega

theorem doubleSafe (ask : Ask) (fuel slot lo pos next : Nat)
    (align : Aligned lo next) (span : next * 2^fuel = 2048) :
    Path ask slot (fuel + (hopBits-1)) (some (lo,pos)) (doubling ask fuel slot lo pos next) := by
  induction fuel generalizing slot lo pos next with
  | zero =>
    have done : ¬doubleTest next := by
      simp only [Nat.pow_zero,Nat.mul_one] at span
      rw [span]
      decide
    simp only [doubling,decide_eq_true done]
    exact ⟨rfl,Nat.zero_le _,by simp,by simp⟩
  | succ k ih =>
    have ⟨active,range,width,linked,size⟩ := doublingStep align span
    rw [doubling]
    simp only [if_pos active]
    rw [show k+1+(hopBits-1) = k+(hopBits-1)+1 by omega]
    cases h : ask slot next with
    | none =>
      have tail := halfSafe ask (hopBits-1) (slot+1) lo pos next range active width
      have relaxed : Path ask (slot+1) (k+(hopBits-1)) (some (lo,pos)) (halve ask (hopBits-1) (slot+1) lo pos next) :=
        {tail with short := Nat.le_trans tail.short (Nat.le_add_left _ _)}
      simpa only [h] using prepend (old := some (lo,pos)) relaxed active (Or.inl rfl)
    | some p =>
      have tail := ih (slot+1) next p _ linked size
      simpa only [h] using prepend (old := some (lo,pos)) tail active (Or.inr ⟨p,rfl,h⟩)

theorem searchSafe (ask : Ask) : Path ask 0 21 none (search ask) := by
  unfold search
  cases h : ask 0 0 with
  | none =>
    have empty : Path ask 1 20 none ⟨[],.nothing,true⟩ := ⟨rfl,Nat.zero_le _,by simp,by simp⟩
    simpa only [h] using prepend (old := none) empty (Nat.zero_le lastDouble) (Or.inl rfl)
  | some p =>
    have tail := doubleSafe ask (hopBits+1) 1 0 p 1 (Or.inl ⟨rfl,rfl⟩) (by decide)
    simpa only [h] using prepend (old := none) tail (Nat.zero_le lastDouble) (Or.inr ⟨p,rfl,h⟩)

theorem spareProbe (ask : Ask) : (search ask).steps.length < probes := by
  exact Nat.lt_succ_of_le (searchSafe ask).short

theorem selectedProbe {ask : Ask} {n p : Nat} (found : (search ask).outcome = .found n p) :
    ∃ slot, slot < probes ∧ (search ask).steps[slot]? = some ⟨n,some p⟩ ∧
      n ≤ lastDouble ∧ ask slot n = some p := by
  have safe := searchSafe ask
  have mem : (⟨n,some p⟩ : Question) ∈ (search ask).steps :=
    (safe.origin n p found).resolve_left (by simp)
  obtain ⟨slot,step⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨slotLt,_⟩ := List.getElem?_eq_some_iff.mp step
  have selected := safe.linked slot _ step
  exact ⟨slot,Nat.lt_trans slotLt (spareProbe ask),step,selected.1,by simpa using selected.2.symm⟩

#print axioms prepend
#print axioms midpoint
#print axioms halfWidth
#print axioms halfSafe
#print axioms doublingStep
#print axioms doubleSafe
#print axioms searchSafe
#print axioms spareProbe
#print axioms selectedProbe

end Ghost.RestorePlan

import PathShape

namespace Ghost.Range

def evaluate (K : Hash) (root : Digest) (x : Node) (p : Path) (s : Slot) : Option Position :=
  (checkedClimb K s.offset x 0 p.siblings).bind fun (peak,localWork) =>
    (checkedSum localWork (p.start s)).bind fun prior =>
      (runBag K (p.start s ++ peak :: p.rest s)).bind fun top =>
        if K (rootInput p.count top) = root then some ⟨prior,top.work⟩ else none

def verify (K : Hash) (root : Digest) (i : Nat) (x : Node) (p : Path) : Option Position :=
  if i ≥ p.count then none else
    (locate (peaks p.count) i).bind fun s =>
      if p.shape s then evaluate K root x p s else none

variable {p : Path} {K : Hash} {s : Slot} {root : Digest} {x : Node} {i : Nat} {out : Position}

theorem evaluateExact :
    evaluate K root x p s = some out ↔
    p.total x < capacity ∧ commit K p.count (p.full K s x) = root ∧
      out = ⟨p.before s,p.total x⟩ := by
  simp only [evaluate,exactClimb K _ _ _ _ (Nat.zero_le _),Nat.zero_add]
  have place := includesWork p s x
  unfold Path.before at place
  have inner : x.work + weight p.siblings ≤ p.total x := by unfold Path.total; omega
  by_cases fit : x.work + weight p.siblings < capacity
  · rw [if_pos fit]
    simp only [Option.bind_some,sumExact]
    by_cases room : toLeft s.offset p.siblings + weight (p.start s) < capacity
    · rw [if_pos room]
      simp only [Option.bind_some]
      rw [← Path.full,runExact K (fullNotEmpty p K s x),fullWeight]
      by_cases good : p.total x < capacity
      · rw [if_pos good]
        simp only [Option.bind_some,bagWeight,fullWeight,commit,Path.before,good,true_and]
        split <;> simp_all [eq_comm]
      · simp [good]
    · have bad : ¬p.total x < capacity := by omega
      simp [room,bad]
  · have bad : ¬p.total x < capacity := by omega
    simp [fit,bad]

theorem verification (limit : p.count < 2^64) :
    verify K root i x p = some out ↔
    ∃ spot, Ready i p spot ∧ p.total x < capacity ∧
      commit K p.count (p.full K spot x) = root ∧ out = ⟨p.before spot,p.total x⟩ := by
  constructor
  · intro result
    unfold verify at result
    split at result
    · contradiction
    · cases hit : locate (peaks p.count) i with
      | none => simp [hit] at result
      | some spot =>
        simp only [hit,Option.bind_some] at result
        split at result
        · exact ⟨spot,⟨limit,hit,by assumption⟩,evaluateExact.mp result⟩
        · contradiction
  · rintro ⟨spot,ready,facts⟩
    have valid := (exactShape ready).1
    simp only [verify,if_neg (Nat.not_le.mpr valid),ready.here,Option.bind_some,if_pos ready.shape]
    exact evaluateExact.mpr facts

theorem withinTotal (limit : p.count < 2^64) (pass : verify K root i x p = some out) :
    i < p.count ∧ out.prior+x.work ≤ out.total ∧ out.total < capacity := by
  obtain ⟨spot,ready,fits,_,rfl⟩ := (verification limit).mp pass
  exact ⟨(exactShape ready).1,includesWork p spot x,fits⟩

theorem noOverflow (limit : p.count < 2^64) (overflow : capacity ≤ p.total x) :
    verify K root i x p = none := by
  cases value : verify K root i x p with
  | none => rfl
  | some out =>
    obtain ⟨_,_,fit,_⟩ := (verification limit).mp value
    omega

end Ghost.Range

#print axioms Ghost.Range.evaluateExact
#print axioms Ghost.Range.verification
#print axioms Ghost.Range.withinTotal
#print axioms Ghost.Range.noOverflow

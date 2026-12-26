import PayNumbers

namespace Ghost.CoinAdmission

def terms (t : Terms) : Claim.Request :=
  match t.partialAmount with
  | none => .full t.recipient
  | some x => .part t.recipient x

def source (s : Snapshot) (holder : Nat) : Claim.Coin :=
  ⟨holder,s.coin.number,s.coin.amount⟩

def quote (s : Snapshot) (t : Terms) : Claim.Quote := ⟨s.fee,t.limit⟩

def target (s : Snapshot) (t : Terms) (holder : Nat) : Claim.Target :=
  let r := request s t
  ⟨t.recipient,r.payout,⟨holder,r.nextNumber,r.change⟩⟩

theorem exactPlan (s : Snapshot) (t : Terms) (holder : Nat) :
    Claim.plan (source s holder) (quote s t) (terms t) = some (target s t holder) ↔ Within s t := by
  cases h : t.partialAmount with
  | none =>
    simp [terms,h,Claim.fullPlan,Claim.admissible,target,source,quote,request,Within]
    omega
  | some n =>
    simp [terms,h,Claim.partPlan,Claim.admissible,target,source,quote,request,Within]
    omega

theorem plannedIff (s : Snapshot) (t : Terms) (holder : Nat) :
    (run (approval s t)).error = none ↔ Available s t ∧
      Claim.plan (source s holder) (quote s t) (terms t) = some (target s t holder) := by
  rw [approvalIff,exactPlan]

variable {s : Snapshot} {t : Terms}

theorem balance (ok : (run (approval s t)).error = none) :
    s.coin.amount = (request s t).payout + (request s t).change + (request s t).fee ∧
    (request s t).fee ≤ t.limit ∧ 0 < (request s t).payout ∧
    (request s t).nextNumber = s.coin.number + 1 ∧ (request s t).nextNumber < 2^64 := by
  have plan := ((plannedIff s t 0).mp ok).2
  have nz : (target s t 0).out ≠ 0 :=
    fun e => ((approvalIff s t).mp ok).2.2.2.1 ((Claim.destinations plan).1.mp e)
  have positive := Nat.pos_of_ne_zero nz
  exact ⟨Claim.conserved plan,(Claim.approved plan).1,positive,(Claim.payoutNumber plan positive).2⟩

theorem fullIff (ok : (run (approval s t)).error = none) :
    (request s t).change = 0 ↔ t.partialAmount = none := by
  have rule := Claim.zeroOnlyAfterFull ((plannedIff s t 0).mp ok).2
  change (target s t 0).change.value = 0 ↔ _
  rw [rule]
  cases h : t.partialAmount <;> simp [terms,h,target]

theorem partialBounds {n : Nat} (ok : (run (approval s t)).error = none)
    (part : t.partialAmount = some n) :
    (request s t).payout = n ∧ 0 < n ∧ n + s.fee < s.coin.amount ∧
    0 < (request s t).change ∧ (request s t).change = s.coin.amount - n - s.fee := by
  have bounds := ((approvalIff s t).mp ok).2.2.2.2.1 n part
  simp [request,part]
  omega

-- The actual builder subtracts payout then price. Approval checked
-- price first. Both orders are defined and agree on the same change.
theorem arithmetic (ok : (run (approval s t)).error = none) (bound : s.coin.amount ≤ limit) :
    checkedPayout s t = some (request s t).payout ∧
    checkedChange s (request s t).payout = some (request s t).change ∧
    (request s t).payout ≤ limit ∧ (request s t).change ≤ limit ∧ s.fee ≤ limit := by
  have safe := Claim.builderBalance ((plannedIff s t 0).mp ok).2
  change (request s t).payout ≤ s.coin.amount ∧ s.fee ≤ s.coin.amount - (request s t).payout ∧
    s.coin.amount - (request s t).payout - s.fee = (request s t).change at safe
  have priced := Nat.le_of_lt ((approvalIff s t).mp ok).2.2.1
  refine ⟨?_,?_,by omega⟩
  · cases h : t.partialAmount <;> simp [request,checkedPayout,h,checkedDifference priced bound]
  · rw [checkedChange,← safe.2.2,checkedSub,if_pos safe.1,Option.bind_some]
    exact checkedDifference safe.2.1 (Nat.le_trans (Nat.sub_le _ _) bound)

theorem positiveChangeExists (s : Snapshot) (t : Terms)
    (available : Available s t) (limitOk : s.fee ≤ t.limit)
    (recipient : t.recipient ≠ 0) (step : s.coin.number + 1 < 2^64) :
    (∃ n, (run (approval s {t with partialAmount := some n})).error = none) ↔
      s.fee + 2 ≤ s.coin.amount := by
  constructor
  · rintro ⟨n,ok⟩
    have h := ((approvalIff _ _).mp ok).2.2.2.2.1 n rfl
    omega
  · intro enough
    refine ⟨1,(approvalIff _ _).mpr ⟨available,limitOk,by omega,recipient,?_,step⟩⟩
    intro n same
    change some 1 = some n at same
    cases same
    omega

#print axioms exactPlan
#print axioms plannedIff
#print axioms balance
#print axioms fullIff
#print axioms partialBounds
#print axioms arithmetic
#print axioms positiveChangeExists

end Ghost.CoinAdmission

/- The native high-level coin spend API, after opening, marker and chain
   checks. Identifiers stand for complete key bytes. A failed backup parse
   has no identifier. Later proof, randomness and reserved-field checks can
   still reject any plan. -/
namespace Ghost.Claim

structure Coin where
  key : Nat
  number : Nat
  value : Nat
  deriving DecidableEq

structure Quote where
  fee : Nat
  limit : Nat
  deriving DecidableEq

inductive Request where
  | part (recipient amount : Nat)
  | full (recipient : Nat)
  | claim (next : Nat) (backup : Option Nat)
  deriving DecidableEq

structure Target where
  recipient : Nat
  out : Nat
  change : Coin
  deriving DecidableEq

def admissible (c : Coin) (q : Quote) : Prop := q.fee ≤ q.limit ∧ q.fee < c.value

def plan (c : Coin) (q : Quote) (r : Request) : Option Target :=
  if q.fee > q.limit then none else
  if q.fee ≥ c.value then none else
  let net := c.value - q.fee
  match r with
  | .part a n =>
    if a = 0 ∨ n = 0 ∨ net ≤ n ∨ 2^64 ≤ c.number + 1 then none else
    some ⟨a, n, ⟨c.key, c.number + 1, net - n⟩⟩
  | .full a =>
    if a = 0 ∨ 2^64 ≤ c.number + 1 then none else
    some ⟨a, net, ⟨c.key, c.number + 1, 0⟩⟩
  | .claim k saved =>
    if k = c.key ∨ saved ≠ some k then none else
    some ⟨0, 0, ⟨k, 0, net⟩⟩

variable {c : Coin} {q : Quote} {t : Target} {r : Request}

theorem partPlan {a n} :
    plan c q (.part a n) = some t ↔
    admissible c q ∧ a ≠ 0 ∧ 0 < n ∧ n < c.value - q.fee ∧ c.number + 1 < 2^64 ∧
      t = ⟨a, n, ⟨c.key, c.number + 1, c.value - q.fee - n⟩⟩ := by
  simp [plan, admissible, not_or, and_assoc, Nat.pos_iff_ne_zero, eq_comm, Nat.lt_sub_iff_add_lt]
  omega

theorem fullPlan {a} :
    plan c q (.full a) = some t ↔
    admissible c q ∧ a ≠ 0 ∧ c.number + 1 < 2^64 ∧
      t = ⟨a, c.value - q.fee, ⟨c.key, c.number + 1, 0⟩⟩ := by
  simp [plan, admissible, not_or, and_assoc, eq_comm]
  omega

theorem claimPlan {k saved} :
    plan c q (.claim k saved) = some t ↔
    admissible c q ∧ k ≠ c.key ∧ saved = some k ∧
      t = ⟨0, 0, ⟨k, 0, c.value - q.fee⟩⟩ := by
  simp [plan, admissible, not_or, and_assoc, eq_comm]

theorem approved (h : plan c q r = some t) : admissible c q := by
  cases r with
  | part => exact (partPlan.mp h).1
  | full => exact (fullPlan.mp h).1
  | claim => exact (claimPlan.mp h).1

theorem conserved (h : plan c q r = some t) :
    c.value = t.out + t.change.value + q.fee := by
  have lt := (approved h).2
  cases r with
  | part =>
    obtain ⟨_, _, _, n, _, rfl⟩ := partPlan.mp h
    dsimp
    omega
  | full =>
    obtain ⟨_, _, _, rfl⟩ := fullPlan.mp h
    dsimp
    omega
  | claim =>
    obtain ⟨_, _, _, rfl⟩ := claimPlan.mp h
    dsimp
    omega

theorem builderBalance (h : plan c q r = some t) :
    t.out ≤ c.value ∧ q.fee ≤ c.value - t.out ∧
      c.value - t.out - q.fee = t.change.value := by
  have total := conserved h
  omega

theorem destinations (h : plan c q r = some t) :
    (t.out = 0 ↔ t.recipient = 0) ∧
    (t.out = 0 ↔ t.change.key ≠ c.key) ∧
    (t.out = 0 ↔ t.change.number = 0) := by
  have lt := (approved h).2
  cases r with
  | part =>
    obtain ⟨_, a, n, _, _, rfl⟩ := partPlan.mp h
    simp [a, Nat.ne_of_gt n]
  | full =>
    obtain ⟨_, a, _, rfl⟩ := fullPlan.mp h
    simp [a, Nat.ne_of_gt (Nat.sub_pos_of_lt lt)]
  | claim =>
    obtain ⟨_, key, _, rfl⟩ := claimPlan.mp h
    simp [key]

theorem holderEvidence (h : plan c q r = some t) (moved : t.change.key ≠ c.key) :
    r = .claim t.change.key (some t.change.key) ∧ t.change.number = 0 ∧
    t.out = 0 ∧ t.recipient = 0 ∧ t.change.value = c.value - q.fee ∧ 0 < t.change.value := by
  cases r with
  | part =>
    obtain ⟨_, _, _, _, _, rfl⟩ := partPlan.mp h
    exact (moved rfl).elim
  | full =>
    obtain ⟨_, _, _, rfl⟩ := fullPlan.mp h
    exact (moved rfl).elim
  | claim =>
    obtain ⟨ok, _, rfl, rfl⟩ := claimPlan.mp h
    exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.sub_pos_of_lt ok.2⟩

theorem payoutNumber (h : plan c q r = some t) (paid : 0 < t.out) :
    t.change.key = c.key ∧ t.change.number = c.number + 1 ∧ t.change.number < 2^64 := by
  cases r with
  | part =>
    obtain ⟨_, _, _, _, bound, rfl⟩ := partPlan.mp h
    exact ⟨rfl, rfl, bound⟩
  | full =>
    obtain ⟨_, _, bound, rfl⟩ := fullPlan.mp h
    exact ⟨rfl, rfl, bound⟩
  | claim =>
    obtain ⟨_, _, _, rfl⟩ := claimPlan.mp h
    exact (Nat.lt_irrefl 0 paid).elim

theorem zeroOnlyAfterFull (h : plan c q r = some t) :
    t.change.value = 0 ↔ r = .full t.recipient := by
  have lt := (approved h).2
  cases r with
  | part =>
    obtain ⟨_, _, _, n, _, rfl⟩ := partPlan.mp h
    simp [Nat.ne_of_gt (Nat.sub_pos_of_lt n)]
  | full =>
    obtain ⟨_, _, _, rfl⟩ := fullPlan.mp h
    simp
  | claim =>
    obtain ⟨_, _, _, rfl⟩ := claimPlan.mp h
    simp [Nat.ne_of_gt (Nat.sub_pos_of_lt lt)]

theorem lastNumber (h : plan c q r = some t) (last : c.number = 2^64 - 1) :
    r = .claim t.change.key (some t.change.key) := by
  apply (holderEvidence h _).1
  apply (destinations h).2.1.mp
  apply Classical.byContradiction
  intro other
  have bound := (payoutNumber h (Nat.pos_of_ne_zero other)).2
  omega

theorem intentUnique {s} (h : plan c q r = some t) (k : plan c q s = some t) :
    r = s := by
  by_cases moved : t.change.key ≠ c.key
  · exact (holderEvidence h moved).1.trans (holderEvidence k moved).1.symm
  by_cases empty : t.change.value = 0
  · exact ((zeroOnlyAfterFull h).mp empty).trans ((zeroOnlyAfterFull k).mp empty).symm
  have part : ∀ u, plan c q u = some t → u = .part t.recipient t.out := by
    intro u ok
    cases u with
    | part => obtain ⟨_, _, _, _, _, rfl⟩ := partPlan.mp ok; rfl
    | full => obtain ⟨_, _, _, rfl⟩ := fullPlan.mp ok; exact (empty rfl).elim
    | claim => obtain ⟨_, key, _, rfl⟩ := claimPlan.mp ok; exact (moved key).elim
  exact (part _ h).trans (part _ k).symm

end Ghost.Claim

#print axioms Ghost.Claim.partPlan
#print axioms Ghost.Claim.fullPlan
#print axioms Ghost.Claim.claimPlan
#print axioms Ghost.Claim.approved
#print axioms Ghost.Claim.conserved
#print axioms Ghost.Claim.builderBalance
#print axioms Ghost.Claim.destinations
#print axioms Ghost.Claim.holderEvidence
#print axioms Ghost.Claim.payoutNumber
#print axioms Ghost.Claim.zeroOnlyAfterFull
#print axioms Ghost.Claim.lastNumber
#print axioms Ghost.Claim.intentUnique

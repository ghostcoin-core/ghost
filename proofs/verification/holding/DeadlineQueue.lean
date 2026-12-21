import ChallengeBook

namespace Ghost.HoldCheck

/-- The minimum-first order exposed by successive heap pops. The
    identifier is abstract. Equal deadlines may occur in either order. -/
abbrev Queue := List (Nat × Nat)
def ordered (q : Queue) := q.Pairwise fun a b => a.1 ≤ b.1
def pop (now : Nat) : Queue → Queue
  | [] => []
  | e :: q => if e.1 ≤ now then pop now q else e :: q

def clean (now latest : Nat) (q : Queue) := if latest ≤ now then [] else pop now q

variable {q : Queue} {n t c : Nat}

theorem popExact (h : ordered q) (n : Nat) :
    pop n q = q.filter (fun e => n < e.1) := by
  induction q with
  | nil => rfl
  | cons e q ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp h
    by_cases expired : e.1 ≤ n
    · simp [pop,expired,Nat.not_lt_of_ge expired,ih rest]
    have keep := Nat.lt_of_not_le expired
    rw [pop,if_neg expired]
    symm
    apply List.filter_eq_self.mpr
    intro d hd
    rcases List.mem_cons.mp hd with rfl | mem
    · exact decide_eq_true keep
    exact decide_eq_true (Nat.lt_of_lt_of_le keep (head d mem))

theorem cleanExact (h : ordered q) (ub : ∀ e ∈ q, e.1 ≤ t) (n : Nat) :
    clean n t q = q.filter (fun e => n < e.1) := by
  unfold clean
  split
  next le =>
    symm
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d hd
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hd
    exact (Nat.not_lt_of_ge (Nat.le_trans (ub d mem) le)) (of_decide_eq_true ok)
  next => exact popExact h n

def records (c : Nat) (x : Slot) (q : Queue) :=
  ∀ d, (d,c) ∈ q ↔ ∃ u, x = some ⟨d,u⟩

theorem retained (h : ordered q) (ub : ∀ e ∈ q, e.1 ≤ t) {x}
    (same : records c x q) (n : Nat) : records c (prune n x) (clean n t q) := by
  intro d
  rw [cleanExact h ub,List.mem_filter,same]
  rcases x with _|⟨b,u⟩
  · simp [prune]
  by_cases lt : n < b <;> simp [prune,Option.filter,lt] <;> omega

theorem orderPreserved (h : ordered q) (ub : ∀ e ∈ q, e.1 ≤ t) (n : Nat) :
    ordered (clean n t q) := by
  rw [cleanExact h ub]
  exact List.Pairwise.filter _ h

theorem emptyAfterIdle (h : ordered q) (ub : ∀ e ∈ q, e.1 ≤ t) {x}
    (same : records c x q) (passed : t ≤ n) : prune n x = none := by
  have out := retained h ub same n
  rw [clean,if_pos passed] at out
  cases e : prune n x with
  | none => rfl
  | some y => exact False.elim (List.not_mem_nil ((out _).mpr ⟨y.used,e⟩))

theorem stableDeadline {x c v a b} (same : records n x q)
    (ok : (verify c v a b x).1 = .accepted) :
    records n (verify c v a b x).2 q := by
  obtain ⟨d,h,s,_⟩ := consume ok
  intro j
  rw [same,s,h]
  simp

end Ghost.HoldCheck

#print axioms Ghost.HoldCheck.popExact
#print axioms Ghost.HoldCheck.cleanExact
#print axioms Ghost.HoldCheck.retained
#print axioms Ghost.HoldCheck.orderPreserved
#print axioms Ghost.HoldCheck.emptyAfterIdle
#print axioms Ghost.HoldCheck.stableDeadline

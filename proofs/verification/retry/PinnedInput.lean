import Std

namespace Ghost.Retry

-- A locator for an unspent coin already returned by a checked restoration.
-- Tree zero also covers a missing tree index in the page representation.
structure Coin where
  tree : Nat
  position : Nat
  number : Nat
  amount : Nat
  deriving DecidableEq

structure Ticket where
  coin : Coin
  fee : Nat
  deriving DecidableEq

def same (c p : Coin) : Bool :=
  c.tree == p.tree && c.position == p.position && c.number == p.number && c.amount == p.amount

def retain (pin : Option Coin) (c : Coin) : Option Coin :=
  match pin with
  | none => some c
  | some p => if same c p then some p else none

def prepare (out : Nat) (pin : Option Coin) (scan : Ticket) : Option Coin :=
  if out + scan.fee > scan.coin.amount then none else retain pin scan.coin

-- A successful preparation pins the locator before the prover runs.
-- A rejected preparation can never change the pin. The overapproximation
-- allows later attempts even if the actual proof loop has already stopped.
def prepared (out : Nat) : Option Coin → List Ticket → List Ticket
  | _,[] => []
  | pin,t::rest =>
    match prepare out pin t with
    | none => prepared out pin rest
    | some c => t :: prepared out (some c) rest

variable {c p : Coin} {o : Nat} {ts : List Ticket} {t : Ticket}

theorem sameIff (a b : Coin) : same a b = true ↔ a = b := by
  cases a
  cases b
  simp [same,and_assoc]

theorem keepExactly (pin : Option Coin) :
    retain pin c = some p ↔ p = c ∧ (pin = none ∨ pin = some c) := by
  cases pin with
  | none => simp [eq_comm,retain]
  | some saved =>
    simp only [retain,sameIff]
    by_cases eq : c = saved
    · subst c; simp [eq_comm]
    · simp [eq,Ne.symm eq]

theorem canPrepare (pin : Option Coin) :
    prepare o pin t = some p ↔
      p = t.coin ∧ o+t.fee ≤ t.coin.amount ∧ (pin = none ∨ pin = some t.coin) := by
  unfold prepare
  split
  · simp_all [Nat.not_le.mpr]
  · rename_i h
    simp [keepExactly,Nat.le_of_not_gt h]

theorem pinned (accepted : t ∈ prepared o (some c) ts) :
    t.coin = c ∧ o+t.fee ≤ c.amount := by
  induction ts with
  | nil => contradiction
  | cons x xs ih =>
    rw [prepared] at accepted
    cases h : prepare o (some c) x with
    | none =>
      simp only [h] at accepted
      exact ih accepted
    | some p =>
      obtain ⟨coin,within,fixed⟩ := (canPrepare _).mp h
      have eq : c = x.coin := by simpa using fixed
      have key : p = c := coin.trans eq.symm
      simp only [h,key,List.mem_cons] at accepted
      rcases accepted with rfl | more
      · rw [eq]; exact ⟨rfl,within⟩
      · exact ih more

theorem oneLocator (o : Nat) (pin : Option Coin) (ts : List Ticket) :
    ∃ c : Coin, ∀ u ∈ prepared o pin ts, u.coin = c ∧ o+u.fee ≤ c.amount := by
  induction ts with
  | nil => exact ⟨⟨0,0,0,0⟩,fun _ h => by contradiction⟩
  | cons t ts ih =>
    rw [prepared]
    cases h : prepare o pin t with
    | none => exact ih
    | some p =>
      have ok := (canPrepare _).mp h
      refine ⟨p,?_⟩
      intro u mem
      rcases List.mem_cons.mp mem with rfl | tail
      · rw [ok.1]; exact ⟨rfl,ok.2.1⟩
      · exact pinned tail

theorem neverPaysChange (accepted : t ∈ prepared o (some c) ts)
    (fee : 0 < t.fee) {next : Ticket}
    (change : next.coin.amount = c.amount - (o + t.fee)) :
    next ∉ prepared o (some c) ts := by
  intro later
  have eq := (pinned later).1
  have := (pinned accepted).2
  rw [eq] at change
  omega

theorem cannotMove (accepted : t ∈ prepared o (some c) ts) :
    t.coin.tree = c.tree ∧ t.coin.position = c.position ∧ t.coin.number = c.number ∧
    t.coin.amount = c.amount := by
  rw [(pinned accepted).1]
  simp

end Ghost.Retry

#print axioms Ghost.Retry.sameIff
#print axioms Ghost.Retry.keepExactly
#print axioms Ghost.Retry.canPrepare
#print axioms Ghost.Retry.pinned
#print axioms Ghost.Retry.oneLocator
#print axioms Ghost.Retry.neverPaysChange
#print axioms Ghost.Retry.cannotMove

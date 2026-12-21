import Population
import Books
import Supply

namespace Ghost.Supply

open Ghost.Opening Ghost.Journal

structure State where
  accounts : Wallets
  pool : Escrow.Book
  slots : Escrow.Slots
  retired : Nat

def stock (xs : List Holder) (s : State) :=
  totalOf s.accounts xs + Escrow.value s.pool + s.retired

structure Safe (xs : List Holder) (s : State) : Prop where
  distinct : xs.Nodup
  backed : Escrow.Backed s.slots s.pool
  bound : stock xs s < 2^256

structure Unchanged (xs : List Holder) (s t : State) : Prop where
  equal : stock xs t = stock xs s
  retired : s.retired ≤ t.retired
  backed : Escrow.Backed t.slots t.pool

variable {xs : List Holder} {s t u : State}

theorem Unchanged.safe (h : Unchanged xs s t) (start : Safe xs s) : Safe xs t :=
  ⟨start.distinct, h.backed, h.equal.symm ▸ start.bound⟩

theorem Unchanged.trans (first : Unchanged xs s t)
    (second : Unchanged xs t u) : Unchanged xs s u :=
  ⟨second.equal.trans first.equal, Nat.le_trans first.retired second.retired, second.backed⟩

theorem fromNothing (xs : List Holder) (b : Wallets) (keys : xs.Nodup)
    (cap : totalOf b xs < 2^256) : Safe xs ⟨b, ⟨0,0,0⟩, [], 0⟩ :=
  ⟨keys, Escrow.emptyBooks, cap⟩

theorem spendable (ok : Safe xs s) :
    totalOf s.accounts xs + (s.pool.incoming - s.pool.outgoing) +
    Escrow.reserve s.slots + s.retired = stock xs s := by
  rw [← ok.backed.exactReserve]
  unfold stock Escrow.value
  omega

theorem accountWord (ok : Safe xs s) {a : Holder} (inside : a ∈ xs) :
    s.accounts a < 2^256 := by
  have h := amountWithin ok.distinct inside s.accounts
  have := ok.bound
  unfold stock at *
  omega

end Ghost.Supply

#print axioms Ghost.Supply.Unchanged.safe
#print axioms Ghost.Supply.Unchanged.trans
#print axioms Ghost.Supply.fromNothing
#print axioms Ghost.Supply.spendable
#print axioms Ghost.Supply.accountWord

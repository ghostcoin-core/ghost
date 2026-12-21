import Slots

namespace Ghost.Supply

open Ghost.Opening (Holder Wallets credit debit sumCredit sumDebit totalOf)
variable {xs : List Holder} {s : State} {who payer : Holder} {tip burn total : Nat}

def hiddenFee (s : State) (who : Holder) (total tip burn : Nat) : State :=
  ⟨credit s.accounts who tip, {s.pool with outgoing := s.pool.outgoing + total},
    s.slots, s.retired + burn⟩

theorem policyCharge (start : Safe xs s) (inBook : who ∈ xs)
    (cover : s.pool.outgoing + total ≤ s.pool.incoming) (exactFee : total = tip + burn) :
    Unchanged xs s (hiddenFee s who total tip burn) := by
  have k := sumCredit start.distinct inBook s.accounts tip
  have h := start.backed
  have bound := h.fits.1
  refine ⟨?_, Nat.le_add_right .., ⟨⟨bound, Nat.lt_of_le_of_lt cover bound,
    h.fits.2.2⟩, cover, h.exactReserve, h.unique, h.valid⟩⟩
  simp only [stock, hiddenFee, Escrow.value]
  omega

/-- A funded transfer of value, a tip, or an external gas charge. The
sender and recipient may be the same account. -/
def publicDebit (s : State) (payer who : Holder) (total returned retired : Nat) : State :=
  ⟨credit (debit s.accounts payer total) who returned, s.pool, s.slots, s.retired + retired⟩

theorem publicCharge (start : Safe xs s) (source : payer ∈ xs) (to : who ∈ xs)
    (funded : total ≤ s.accounts payer) (exactFee : total = tip + burn) :
    Unchanged xs s (publicDebit s payer who total tip burn) := by
  have payment := sumDebit start.distinct source s.accounts funded
  have income := sumCredit start.distinct to (debit s.accounts payer total) tip
  refine ⟨?_, Nat.le_add_right .., start.backed⟩
  simp only [stock, publicDebit]
  omega

def privateDeposit (s : State) (fromAccount : Holder) (n : Nat) : State :=
  ⟨debit s.accounts fromAccount n, {s.pool with incoming := s.pool.incoming+n},
   s.slots, s.retired⟩

theorem fundReserve {amount : Nat} (start : Safe xs s) (source : payer ∈ xs)
    (funded : amount ≤ s.accounts payer) (room : s.pool.incoming + amount < 2^256) :
    Unchanged xs s (privateDeposit s payer amount) := by
  have change := Escrow.Change.deposit s.slots s.pool amount room
  have eq := Escrow.conserved start.backed change
  have paid := sumDebit start.distinct source s.accounts funded
  refine ⟨?_, Nat.le_refl _, Escrow.fullBacking start.backed change⟩
  simp only [stock, privateDeposit]
  omega

end Ghost.Supply

#print axioms Ghost.Supply.policyCharge
#print axioms Ghost.Supply.publicCharge
#print axioms Ghost.Supply.fundReserve

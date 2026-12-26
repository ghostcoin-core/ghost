import SharedReadback

namespace Ghost.VMShared

open Ghost.VMFlow
open Ghost.VMStateful (Request Run totalCosts)
open Ghost.GasFees (Offer Eligible buy prepay refund reward burned gross gasUsed returnValue returnGas)

variable {d : Request} {budget : Nat} {tr : Run}

def payerAfter (o : Offer) (balance : Nat) (p : Program) (h : Halt) :=
  balance - prepay o - transfer p h + returnValue o (usage h)

structure Fees (d : Request) (o : Offer) (intrinsic before pool balance limit : Nat) (tr : Run) : Prop where
  cap : refund o (usage tr.last.halt) = min (usage tr.last.halt).counter ((intrinsic + (totalCosts d tr).sum)/5)
  gasUsed : (receipt o before tr.last.halt).gas + refund o (usage tr.last.halt) = intrinsic + (totalCosts d tr).sum
  fee : prepay o = returnValue o (usage tr.last.halt) + reward o (usage tr.last.halt) + burned o (usage tr.last.halt)
  width : (receipt o before tr.last.halt).cumulative < 2^64
  block : (receipt o before tr.last.halt).cumulative +
    returnGas o (usage tr.last.halt) (buy o balance pool).pool = limit
  funds : GasFees.net o (usage tr.last.halt) + transfer d.p tr.last.halt ≤ balance
  conserved : payerAfter o balance d.p tr.last.halt + transfer d.p tr.last.halt +
    reward o (usage tr.last.halt) + burned o (usage tr.last.halt) = balance

variable {o : Offer} {intrinsic before pool balance limit : Nat}

theorem settle (checked : Checked d budget tr) (ok : Eligible o balance pool)
    (value : o.value = d.p.value)
    (bought : intrinsic + budget = o.limit) (block : before + pool = limit) (bounded : limit < 2^64) :
    Fees d o intrinsic before pool balance limit tr := by
  have total := (charge checked).2
  have valid : (usage tr.last.halt).left ≤ o.limit := by omega
  have amount : gross o (usage tr.last.halt) = intrinsic + (totalCosts d tr).sum := by
    unfold gross gasUsed
    omega
  have cap := GasFees.refundExact o (usage tr.last.halt)
  have units := (GasFees.gasIdentity valid).2.2.2.1
  rw [amount] at cap units
  have budgeted := GasFees.receiptBudget ok valid block bounded
  have pre := (GasFees.prepaidWithRoom ok).1
  have split := GasFees.refundAndFee ok.baseBound valid
  have paid := (GasFees.monetaryWords ok valid).2.2.2.2
  have covered : transfer d.p tr.last.halt ≤ o.value := by
    rw [transfer,value]
    split <;> omega
  exact ⟨cap,units,split,budgeted.1,budgeted.2,by omega,by unfold payerAfter; omega⟩

theorem publicAccount {access : List Intrinsic.Access} {scheme fee : Nat}
    (checked : Checked d (accountEntry d.p access fee o balance pool).purchase.left tr)
    (value : o.value = d.p.value)
    (room : Intrinsic.payload (Intrinsic.measure d.p.data access) ≤ Intrinsic.accountLimit)
    (amount : Intrinsic.extra .account scheme = some fee) (admission : GasFees.gate o balance pool = .ok)
    (ready : initialCost d.p access fee ≤ o.limit) (block : before + pool = limit) (bounded : limit < 2^63) :
    (accountEntry d.p access fee o balance pool).verdict = .ready ∧
    Fees d o (initialCost d.p access fee) before pool balance limit tr := by
  have ok := GasFees.accepted.mp admission
  have entry := (accountReady room amount o balance pool).mpr ready
  have sized := Intrinsic.envelope (Intrinsic.counts d.p.data access).1 room Intrinsic.schedule.2.2.2.1
  have gas := (Intrinsic.entryExact sized amount ok (d := .call) entry).2.1
  rw [Intrinsic.listPrice] at gas
  simp only [Intrinsic.fixed,Intrinsic.code,Intrinsic.surcharge,Intrinsic.Destination.commit,
    Nat.add_zero,show (Intrinsic.Destination.call == .coin) = false by rfl,
    show (Intrinsic.Destination.call == .data) = false by rfl,Bool.or_self,Bool.false_eq_true,
    show Intrinsic.Destination.call ≠ .create by decide,↓reduceIte] at gas
  exact ⟨entry,settle checked ok value ((Nat.add_comm _ _).trans gas) block (by omega)⟩

theorem balanceTotal (fees : Fees d o intrinsic before pool balance limit tr)
    {base payer : Rollback.Account} {r : Rollback.Reference} {v : Rollback.View}
    (read : ReceiptState d tr base payer r v) (paid : payer.balance = balance - prepay o)
    {peer : Rollback.Account} (had : (view r).objects d.b = some peer) (miner : Nat) :
    ∃ caller sender, v.objects d.a = some caller ∧ v.objects d.p.context.sender = some sender ∧
      v.objects d.b = some peer ∧
      sender.balance + returnValue o (usage tr.last.halt) + caller.balance + peer.balance +
        (miner + reward o (usage tr.last.halt)) + burned o (usage tr.last.halt) =
          balance + base.balance + peer.balance + miner := by
  obtain ⟨caller,seen,funds,_⟩ := read.storage
  have conserved := fees.conserved
  unfold payerAfter at conserved
  refine ⟨caller,_,seen,read.retained.sender,read.retained.peer.account.trans had,?_⟩
  simp only [debited,paid]
  omega

end Ghost.VMShared

#print axioms Ghost.VMShared.settle
#print axioms Ghost.VMShared.publicAccount
#print axioms Ghost.VMShared.balanceTotal

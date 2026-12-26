import StatefulBridge

namespace Ghost.VMStateful

open Ghost.VMFlow
open Ghost.GasFees (Offer Eligible buy prepay charged refund reward burned gross gasUsed returnValue returnGas)

variable {d : Request} {budget : Nat} {tr : Run}

theorem prior (checked : Checked d budget tr) : Valid d.p budget d.s := by
  rw [← checked.cut]
  exact checked.early.valid

theorem callDebit (checked : Checked d budget tr) :
    (resume d tr.middle).gas + tr.middle.costs.sum + VMCalls.net d.site = d.s.gas ∧
    (resume d tr.middle).gas + 100 ≤ d.s.gas :=
  (childDebit (prior checked) checked.route checked.child).2

theorem charge (checked : Checked d budget tr) :
    (totalCosts d tr).length = (parentEvents d.p tr).length + tr.middle.events.length ∧
    (totalCosts d tr).sum + (usage tr.last.halt).left = budget := by
  have first : tr.first.costs.sum + tr.first.last.gas = budget := checked.early.charged
  rw [checked.cut] at first
  have mid := (callDebit checked).1
  have last := checked.later.charged
  simp [totalCosts,parentEvents,checked.early.count,checked.child.count,checked.later.count]
  omega

theorem combinedBound (checked : Checked d budget tr) :
    (parentEvents d.p tr).length + tr.middle.events.length + tr.last.halt.gas + 97 ≤ budget := by
  have before : tr.first.events.length + tr.first.last.gas ≤ budget := checked.early.bound
  rw [checked.cut] at before
  have child : tr.middle.events.length + tr.middle.halt.gas ≤ VMCalls.grant d.site + 1 :=
    checked.child.bound
  have spent : tr.middle.costs.sum + (usage tr.middle.halt).left = VMCalls.grant d.site :=
    checked.child.charged
  have used := (callDebit checked).1
  have minFee := (VMCalls.netCost (paidCall (prior checked) checked.route)).2.1
  have last := checked.later.bound
  have le : (usage tr.middle.halt).left ≤ tr.middle.halt.gas := by
    simp only [usage]
    split <;> omega
  simp only [parentEvents,List.length_append,List.length_cons]
  omega

theorem parentOrder (checked : Checked d budget tr) :
    (parentEvents d.p tr).Pairwise (fun e u => u.gas < e.gas) ∧
    ∀ e ∈ parentEvents d.p tr, Location d.p e ∧ e.gas ≤ budget := by
  have lower := (callDebit checked).2
  have bound := (prior checked).gasBound.1
  have below : ∀ e ∈ tr.last.events, e.gas < d.s.gas := by
    intro e h
    have seen := (checked.later.locations _ h).2
    omega
  rw [parentEvents,checked.cut]
  refine ⟨List.pairwise_append.mpr ⟨checked.early.decreasing,
    List.pairwise_cons.mpr ⟨below,checked.later.decreasing⟩,?_⟩,?_⟩
  · intro e early u rest
    have later := (checked.early.locations _ early).2.1
    rw [checked.cut] at later
    rcases List.mem_cons.mp rest with rfl|tail
    · exact later
    · exact Nat.lt_trans (below _ tail) later
  · intro e seen
    rcases List.mem_append.mp seen with early|rest
    · obtain ⟨safe,_,le⟩ := checked.early.locations _ early
      exact ⟨safe,le⟩
    rcases List.mem_cons.mp rest with rfl|tail
    · exact ⟨checked.site,bound⟩
    · exact ⟨(checked.later.locations _ tail).1,Nat.le_trans (Nat.le_of_lt (below _ tail)) bound⟩

theorem logCharges (checked : Checked d budget tr) :
    logGas (retained tr.last.halt) + VMCalls.net d.site ≤ (totalCosts d tr).sum := by
  have first : logGas tr.first.last.world.logs ≤ 0 + tr.first.costs.sum := checked.early.toll
  rw [checked.cut] at first
  have mid : logGas (after d tr.middle).logs ≤ logGas d.s.world.logs + tr.middle.costs.sum := by
    rw [after]
    split
    · exact checked.child.toll (by assumption)
    · exact Nat.le_add_right _ _
  simp only [retained]
  split
  · next success =>
      have last : logGas tr.last.halt.world.logs ≤
          logGas (after d tr.middle).logs + tr.last.costs.sum := checked.later.toll success
      simp [totalCosts]
      omega
  · simp [logGas,totalCosts]
    omega

def moved (d : Request) (tr : Run) :=
  if tr.last.halt.why.success then keptValue d tr.middle else 0

def callerBalance (d : Request) (tr : Run) := d.p.context.balance - moved d tr
def calleeBalance (d : Request) (tr : Run) := d.peer.balance + moved d tr

structure Settled (d : Request) (o : Offer) (intrinsic before pool balance limit : Nat) (tr : Run) : Prop where
  cap : refund o (usage tr.last.halt) = min (usage tr.last.halt).counter ((intrinsic + (totalCosts d tr).sum)/5)
  gasUsed : (receipt o before tr.last.halt).gas + refund o (usage tr.last.halt) = intrinsic + (totalCosts d tr).sum
  fee : prepay o = returnValue o (usage tr.last.halt) + reward o (usage tr.last.halt) + burned o (usage tr.last.halt)
  width : (receipt o before tr.last.halt).cumulative < 2^64
  block : (receipt o before tr.last.halt).cumulative +
    returnGas o (usage tr.last.halt) (buy o balance pool).pool = limit
  funds : GasFees.net o (usage tr.last.halt) ≤ balance
  internal : callerBalance d tr + calleeBalance d tr = d.p.context.balance + d.peer.balance

theorem movedFits (checked : Checked d budget tr) :
    moved d tr ≤ d.p.context.balance ∧ calleeBalance d tr < modulus ∧
    callerBalance d tr + calleeBalance d tr = d.p.context.balance + d.peer.balance := by
  have enough := checked.route.balance
  have fits := checked.route.fits
  unfold callerBalance calleeBalance moved keptValue
  split <;> try omega
  split <;> omega

variable {o : Offer} {intrinsic before pool balance limit : Nat}

theorem settle (checked : Checked d budget tr) (ok : Eligible o balance pool)
    (bought : intrinsic + budget = o.limit) (block : before + pool = limit) (bounded : limit < 2^64) :
    Settled d o intrinsic before pool balance limit tr := by
  have total := (charge checked).2
  have valid : (usage tr.last.halt).left ≤ o.limit := by omega
  have amount : gross o (usage tr.last.halt) = intrinsic + (totalCosts d tr).sum := by
    unfold gross gasUsed
    omega
  have cap := GasFees.refundExact o (usage tr.last.halt)
  have units := (GasFees.gasIdentity valid).2.2.2.1
  rw [amount] at cap units
  have budgeted := GasFees.receiptBudget ok valid block bounded
  refine ⟨cap,units,GasFees.refundAndFee ok.baseBound valid,budgeted.1,budgeted.2,?_,
    (movedFits checked).2.2⟩
  have paid := (GasFees.monetaryWords ok valid).2.2.2.2
  omega

theorem publicAccount {access : List Intrinsic.Access} {scheme fee : Nat}
    (checked : Checked d (accountEntry d.p access fee o balance pool).purchase.left tr)
    (room : Intrinsic.payload (Intrinsic.measure d.p.data access) ≤ Intrinsic.accountLimit)
    (amount : Intrinsic.extra .account scheme = some fee) (admission : GasFees.gate o balance pool = .ok)
    (ready : initialCost d.p access fee ≤ o.limit) (block : before + pool = limit) (bounded : limit < 2^63) :
    (accountEntry d.p access fee o balance pool).verdict = .ready ∧
    Settled d o (initialCost d.p access fee) before pool balance limit tr := by
  have ok := GasFees.accepted.mp admission
  have entry := (accountReady room amount o balance pool).mpr ready
  have sized := Intrinsic.envelope (Intrinsic.counts d.p.data access).1 room Intrinsic.schedule.2.2.2.1
  have gas := (Intrinsic.entryExact sized amount ok (d := .call) entry).2.1
  rw [Intrinsic.listPrice] at gas
  simp only [Intrinsic.fixed,Intrinsic.code,Intrinsic.surcharge,Intrinsic.Destination.commit,
    Nat.add_zero,show (Intrinsic.Destination.call == .coin) = false by rfl,
    show (Intrinsic.Destination.call == .data) = false by rfl,Bool.or_self,Bool.false_eq_true,
    show Intrinsic.Destination.call ≠ .create by decide,↓reduceIte] at gas
  exact ⟨entry,settle checked ok ((Nat.add_comm _ _).trans gas) block (by omega)⟩

end Ghost.VMStateful

#print axioms Ghost.VMStateful.prior
#print axioms Ghost.VMStateful.callDebit
#print axioms Ghost.VMStateful.charge
#print axioms Ghost.VMStateful.combinedBound
#print axioms Ghost.VMStateful.parentOrder
#print axioms Ghost.VMStateful.logCharges
#print axioms Ghost.VMStateful.movedFits
#print axioms Ghost.VMStateful.settle
#print axioms Ghost.VMStateful.publicAccount

import SiblingRevisions

namespace Ghost.VMSiblings

open Ghost.VMFlow
open Ghost.VMCalls (grant net)
open Ghost.GasFees (Offer Eligible buy prepay charged refund reward burned gross gasUsed returnValue returnGas)

def Batch.events (e : Env) : Batch → List Event
  | .done _ f => f.events
  | .more x rest => x.before.events ++ event e.p x.before.last :: events e rest

def Batch.children : Batch → List Event
  | .done .. => []
  | .more x rest => x.child.events ++ children rest

def Batch.costs (e : Env) : Batch → List Nat
  | .done _ f => f.costs
  | .more x rest => x.before.costs ++ net (x.site e).site :: (x.child.costs ++ costs e rest)

variable {e : Env} {budget : Nat} {s : Machine} {w : World} {x : Turn} {tr : Batch}

theorem Visit.paid (v : Visit e budget s x) :
    (x.current e).gas + x.child.costs.sum + net (x.site e).site = x.before.last.gas ∧
    (x.current e).gas + 100 ≤ x.before.last.gas := (debitCall v.ready v.run v.child).2

-- The gas returned by a reverted child is available for later calls.
-- Exceptional exits forfeit the rest of the child's grant.
theorem Visit.refunded (v : Visit e budget s x) :
    let saved := (x.site e).hold
    let grant := grant (x.site e).site
    let remaining := (x.current e).gas
    (x.child.halt.why = .reverted → remaining = saved + x.child.halt.gas) ∧
    (x.child.halt.why.exceptional → remaining = saved ∧ x.child.costs.sum = grant) := by
  have left : (x.current e).gas = (x.site e).hold + (usage x.child.halt).left :=
    (debitCall v.ready v.run v.child).1
  have fees : x.child.costs.sum + (usage x.child.halt).left = grant (x.site e).site := v.child.charged
  constructor
  · intro reverted
    simp [left,usage,reverted,Reason.exceptional,Reason.success]
  · intro failed
    simp only [usage,failed,↓reduceIte,Nat.add_zero] at fees left
    exact ⟨left,fees⟩

theorem Verified.charge (ran : Verified e budget s w tr) :
    (tr.costs e).length = (tr.events e).length + tr.children.length ∧
    (tr.costs e).sum + (usage tr.tail.halt).left = s.gas := by
  induction ran with
  | done last _ =>
    simp only [Batch.costs,Batch.tail,Batch.children,Batch.events,List.length_nil,Nat.add_zero]
    exact ⟨last.count,last.charged⟩
  | more v _ ih =>
    obtain ⟨counts,charged⟩ := ih
    have prefixCharge := v.prefixRun.charged
    have childCharge := v.paid.1
    simp [Batch.costs,Batch.events,Batch.children,Batch.tail,v.prefixRun.count,v.child.count]
    omega

theorem Verified.bound (ran : Verified e budget s w tr) :
    (tr.events e).length + tr.children.length + 98 * (tr.sites e).length +
      (usage tr.tail.halt).left ≤ s.gas + 1 := by
  induction ran with
  | @done s w f last _ =>
    have lower : (usage f.halt).left ≤ f.halt.gas := by unfold usage; split <;> simp
    have bound := last.bound
    simp only [Batch.events,Batch.children,Batch.sites,Batch.tail,List.length_nil]
    omega
  | @more s x rest v _ ih =>
    have early := v.prefixRun.bound
    have minimum := (VMCalls.netCost (VMStateful.paidCall v.ready.valid v.run)).2.1
    have bound : x.child.events.length + x.child.halt.gas ≤ grant (x.site e).site + 1 := v.child.bound
    have charged : x.child.costs.sum + (usage x.child.halt).left = grant (x.site e).site := v.child.charged
    have left : (usage x.child.halt).left ≤ x.child.halt.gas := by unfold usage; split <;> simp
    have paid := v.paid.1
    simp only [Batch.events,Batch.children,Batch.sites,Batch.tail,List.length_append,List.length_cons]
    omega

theorem Verified.gasOrder (ran : Verified e budget s w tr) (profile : VMStateful.Profile e.p) :
    (tr.events e).Pairwise (fun u v => v.gas < u.gas) ∧
    ∀ u ∈ tr.events e, Location e.p u ∧ u.gas ≤ s.gas := by
  induction ran with
  | done last _ => exact ⟨last.decreasing,last.locations⟩
  | @more s x rest v _ ih =>
    have less := v.paid.2
    have bound := v.prefixRun.bound
    have site := location profile.width v.ready.valid
    have later : ∀ u ∈ rest.events e, u.gas < x.before.last.gas := by
      intro u member
      have enough := (ih.2 _ member).2
      omega
    rw [Batch.events]
    refine ⟨List.pairwise_append.mpr ⟨v.prefixRun.decreasing,
      List.pairwise_cons.mpr ⟨later,ih.1⟩,?_⟩,?_⟩
    · intro u early k others
      have before := (v.prefixRun.locations _ early).2.1
      rcases List.mem_cons.mp others with rfl|member
      · exact before
      · exact Nat.lt_trans (later k member) before
    · intro u member
      rcases List.mem_append.mp member with early|others
      · have seen := v.prefixRun.locations _ early
        exact ⟨seen.1,seen.2.2⟩
      rcases List.mem_cons.mp others with rfl|later'
      · exact ⟨site,Nat.le_of_add_left_le bound⟩
      · exact ⟨(ih.2 _ later').1,Nat.le_trans (Nat.le_of_lt (later _ later')) (Nat.le_of_add_left_le bound)⟩

variable {o : Offer} {intrinsic prior pool balance limit : Nat}

theorem settle (ran : Verified e budget (initial e budget) (firstPeer e) tr)
    (ok : Eligible o balance pool) (bought : intrinsic + budget = o.limit)
    (block : prior + pool = limit) (bounded : limit < 2^64) :
    let used := usage tr.tail.halt
    let bill := receipt o prior tr.tail.halt
    refund o used = min used.counter ((intrinsic + (tr.costs e).sum)/5) ∧
    bill.gas + refund o used = intrinsic + (tr.costs e).sum ∧
    prepay o = returnValue o used + reward o used + burned o used ∧
    bill.cumulative < 2^64 ∧ bill.cumulative + returnGas o used (buy o balance pool).pool = limit := by
  have total : (tr.costs e).sum + (usage tr.tail.halt).left = budget := ran.charge.2
  have valid : (usage tr.tail.halt).left ≤ o.limit := by omega
  have amount : gross o (usage tr.tail.halt) = intrinsic + (tr.costs e).sum := by
    unfold gross gasUsed
    omega
  have cap := GasFees.refundExact o (usage tr.tail.halt)
  have units := (GasFees.gasIdentity valid).2.2.2.1
  rw [amount] at cap units
  exact ⟨cap,units,GasFees.refundAndFee ok.baseBound valid,GasFees.receiptBudget ok valid block bounded⟩

end Ghost.VMSiblings

#print axioms Ghost.VMSiblings.Visit.paid
#print axioms Ghost.VMSiblings.Visit.refunded
#print axioms Ghost.VMSiblings.Verified.charge
#print axioms Ghost.VMSiblings.Verified.bound
#print axioms Ghost.VMSiblings.Verified.gasOrder
#print axioms Ghost.VMSiblings.settle

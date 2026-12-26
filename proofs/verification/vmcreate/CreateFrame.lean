import CreateDispatch

namespace Ghost.VMCreate

open Ghost.VMFlow

variable {p : Program} {c : Context} {s t : Machine} {budget fuel more : Nat}
  {d : Dispatch} {tr : Record} {h : Halt}

theorem extend (done : simulate p c fuel s = some tr) (fits : fuel ≤ more) :
    simulate p c more s = some tr := by
  induction fuel generalizing s tr more with
  | zero => contradiction
  | succ n ih =>
    cases more with
    | zero => omega
    | succ m =>
      obtain ⟨d,got,step⟩ := Option.bind_eq_some_iff.mp done
      simp only [simulate,got,Option.bind_some]
      cases out : d.next with
      | halt h => simpa [out] using step
      | next t =>
        simp only [out] at step
        obtain ⟨tail,rest,rfl⟩ := Option.map_eq_some_iff.mp step
        simp only [ih rest (show n ≤ m by omega),Option.map_some]

theorem single (left : simulate p c fuel s = some tr) {other : Record}
    (right : simulate p c more s = some other) : tr = other :=
  Option.some.inj ((extend left (Nat.le_max_left fuel more)).symm.trans
    (extend right (Nat.le_max_right fuel more)))

theorem halted (width : p.code.length+32 < 2^63) (ok : Valid p budget s)
    (checked : Sound p c budget s d) (stop : d.next = .halt h) :
    Result p c budget s (last p s d h) := by
  obtain ⟨proper,debit,quiet,_⟩ := checked
  rw [stop] at proper debit
  refine ⟨rfl,?_,?_,proper.2.1,?_,?_⟩
  · cases exit : h.why.exceptional with
    | true => simp [last,usage,exit]
    | false => simpa [last,usage,exit,Nat.add_comm] using debit exit
  · simpa [last,Nat.add_comm] using proper.1
  · simp only [last,List.mem_singleton]
    rintro _ rfl
    exact ⟨location width ok,Nat.le_refl _⟩
  · simp [last,quiet h stop]

theorem advanced (width : p.code.length+32 < 2^63) (ok : Valid p budget s)
    (checked : Sound p c budget s d) (move : d.next = .next t)
    (rest : Result p c budget t tr) :
    Result p c budget s (prepend p s d tr) := by
  obtain ⟨proper,debit,_,link⟩ := checked
  rw [move] at proper debit
  have less := proper.2.1
  change t.gas + d.cost = s.gas at debit
  refine ⟨congrArg Nat.succ rest.count,?_,?_,rest.exit,?_,?_⟩
  · change (d.cost :: tr.costs).sum + (usage tr.halt).left = _
    rw [List.sum_cons,Nat.add_assoc,rest.cost,Nat.add_comm]
    exact debit
  · have size := rest.size
    simp only [prepend,List.length_cons]
    omega
  · intro e present
    rcases List.mem_cons.mp present with rfl|later
    · exact ⟨location width ok,Nat.le_refl _⟩
    obtain ⟨safe,small⟩ := rest.safe e later
    exact ⟨safe,Nat.le_trans small (Nat.le_of_lt less)⟩
  · intro x seen
    rcases List.mem_append.mp seen with first|later
    · have selected : d.attempt = some x := by simpa using first
      obtain ⟨ran,same,ready,op,fee⟩ := link x selected
      exact ⟨ran,s,ok,ready,same,op,List.mem_cons.mpr (.inl fee.symm)⟩
    obtain ⟨ran,u,prior,ready,same,op,paid⟩ := rest.linked x later
    exact ⟨ran,u,prior,ready,same,op,List.mem_cons.mpr (.inr paid)⟩

theorem execute (width : p.code.length+32 < 2^63) (ok : Valid p budget s)
    (done : simulate p c fuel s = some tr) : Result p c budget s tr := by
  induction fuel generalizing s tr with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨d,got,step⟩ := Option.bind_eq_some_iff.mp done
    have checked := dispatchExact width ok got
    cases out : d.next with
    | halt h =>
      simp only [out,Option.some.injEq] at step
      subst tr
      exact halted width ok checked out
    | next t =>
      simp only [out] at step
      obtain ⟨tail,rest,rfl⟩ := Option.map_eq_some_iff.mp step
      have proper := checked.proper
      rw [out] at proper
      exact advanced width ok checked out (ih proper.1 rest)

open Ghost.GasFees (Offer Eligible buy prepay charged refund reward burned net gross gasUsed
  returnValue returnGas)

variable {o : Offer} {gas before pool balance limit intrinsic : Nat}

structure Settled (p : Program) (c : Context) (o : Offer) (gas intrinsic before pool balance limit : Nat)
    (tr : Record) : Prop where
  execution : Result p c gas (start p gas) tr
  cap : refund o (usage tr.halt) = min (usage tr.halt).counter ((intrinsic + tr.costs.sum)/5)
  gasUsed : (receipt o before tr.halt).gas + refund o (usage tr.halt) = intrinsic + tr.costs.sum
  fee : prepay o = returnValue o (usage tr.halt) + reward o (usage tr.halt) + burned o (usage tr.halt)
  width : (receipt o before tr.halt).cumulative < 2^64
  block : (receipt o before tr.halt).cumulative +
    returnGas o (usage tr.halt) (buy o balance pool).pool = limit
  funds : net o (usage tr.halt) + transfer p tr.halt ≤ balance

theorem settle (width : p.code.length+32 < 2^63) (small : gas < 2^63)
    (ok : Eligible o balance pool) (value : o.value = p.value)
    (budget : intrinsic + gas = o.limit) (block : before + pool = limit) (bounded : limit < 2^64)
    (done : simulate p c fuel (start p gas) = some tr) :
    Settled p c o gas intrinsic before pool balance limit tr := by
  have result := execute width (beginFrame p gas small) done
  have total := result.cost
  change tr.costs.sum + (usage tr.halt).left = gas at total
  have valid : (usage tr.halt).left ≤ o.limit := by omega
  have amount : gross o (usage tr.halt) = intrinsic + tr.costs.sum := by unfold gross gasUsed; omega
  have cap := GasFees.refundExact o (usage tr.halt)
  have units := (GasFees.gasIdentity valid).2.2.2.1
  rw [amount] at cap units
  have budgeted := GasFees.receiptBudget ok valid block bounded
  refine ⟨result,cap,units,GasFees.refundAndFee ok.baseBound valid,
    budgeted.1,budgeted.2,?_⟩
  have paid := (GasFees.monetaryWords ok valid).2.2.2.2
  unfold transfer
  split <;> omega

end Ghost.VMCreate

#print axioms Ghost.VMCreate.extend
#print axioms Ghost.VMCreate.single
#print axioms Ghost.VMCreate.halted
#print axioms Ghost.VMCreate.advanced
#print axioms Ghost.VMCreate.execute
#print axioms Ghost.VMCreate.settle

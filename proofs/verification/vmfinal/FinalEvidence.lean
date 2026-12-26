import FinalSummary
import FinalPayer
import FinalChecks

namespace Ghost.VMFinal

theorem canonical : ∃ rows, Replay layout first messages observations rows :=
  correspondence bounds compiled

def disk : Summary :=
  let clean := fun v => (⟨v,v,none,none⟩ : SlotRead)
  ⟨40338350,3513393,1621659,878341,7,
    ⟨false,[clean 88,clean 7,clean 0]⟩,⟨false,[clean 11,clean 13,clean 0]⟩⟩

variable {rows : List Item}

theorem checkpoint (r : Replay layout first messages observations rows) :
    summarize .trie (last layout first rows) (storeAll .trie layout (boot first.images) rows) =
      disk := by
  rw [r.result]
  decide +kernel

theorem balances (r : Replay layout first messages observations rows) :
    let endState := last layout first rows
    endState.used = 878341 ∧ endState.logs = 10 ∧ endState.pool = 1621659 ∧
    endState.index = 7 ∧ endState.payer = 40338350 ∧ endState.beneficiary = 3513393 ∧
    (rows.map (Item.burn layout)).sum = 6148387 := by
  have out := checkpoint r
  have debit : (last layout first rows).payer = 40338350 := congrArg Summary.payer out
  have tip : (last layout first rows).beneficiary = 3513393 := congrArg Summary.beneficiary out
  have logs : (last layout first rows).logs = 10 := by
    rw [(r.totals bounds).2.2.1]
    decide +kernel
  have fees := (r.steps .trie).totals.cash
  change _ = 50000130 at fees
  exact ⟨congrArg Summary.used out,logs,congrArg Summary.pool out,congrArg Summary.index out,
    debit,tip,by omega⟩

end Ghost.VMFinal

#print axioms Ghost.VMFinal.canonical
#print axioms Ghost.VMFinal.checkpoint
#print axioms Ghost.VMFinal.balances

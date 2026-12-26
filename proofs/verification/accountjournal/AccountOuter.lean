import AccountOrder

namespace Ghost.AccountJournal

open Ghost.GasFees (Offer Halt Usage prepay returnValue reward)

theorem frameShape (s : DB) (fresh : ∀ rev ∈ s.live, rev.id < s.nextId)
    (payer to : Address) (amount : Nat) (extra : List Op) (halt : Halt) (after : DB)
    (ok : nodeCall s payer to amount extra halt = some after) :
    Extension s.current.journal after.current.journal ∧
    after.nextId = s.nextId + 1 ∧
    after.live = s.live ++ (if halt = .success then [⟨s.nextId,s.current.journal.entries.length⟩] else []) := by
  by_cases good : halt = .success
  · simp [nodeCall,good] at ok
    subst after
    exact ⟨writesReversible _ _, rfl,by simp [nodeSnapshot,execute,good]⟩
  · rw [failedFrame s payer to amount extra halt good fresh] at ok
    obtain rfl := Option.some.inj ok
    exact ⟨.refl _,rfl,by simp [good]⟩

theorem transactionShape (s : DB) (fresh : ∀ rev ∈ s.live, rev.id < s.nextId)
    (payer to miner : Address) (o : Offer) (extra : List Op) (halt : Halt)
    (left : Nat) (after : DB) (u : Usage)
    (done : nodeTransaction s payer to miner o extra halt left = some (after,u)) :
    Extension s.current.journal after.current.journal ∧
    after.nextId = s.nextId + 1 ∧
    after.live = s.live ++ (if halt = .success then
      [⟨s.nextId,(nodePrepaid s.current payer o).journal.entries.length⟩] else []) := by
  let start := {s with current := nodePrepaid s.current payer o}
  have prepaid : Extension s.current.journal start.current.journal :=
    (writeReversible s.current (.sub payer (prepay o))).trans (writeReversible _ (.nonce payer _))
  cases called : nodeCall start payer to o.value extra halt with
  | none =>
    simp [nodeTransaction,show {s with current := nodePrepaid s.current payer o} = start from rfl,called] at done
  | some frame =>
    have shape := frameShape start fresh payer to o.value extra halt frame called
    simp [nodeTransaction,show {s with current := nodePrepaid s.current payer o} = start from rfl,called] at done
    obtain ⟨rfl,rfl⟩ := done
    refine ⟨(prepaid.trans shape.1).trans ?_,shape.2⟩
    let actual := nodeUsage frame.current halt left
    let back := nodeWrite frame.current (.add payer (returnValue o actual))
    exact (writeReversible frame.current (.add payer (returnValue o actual))).trans
      (writeReversible back (.add miner (reward o actual)))

-- A caller's earlier revision cancels even a completed fee settlement.
-- The inner success snapshot may still be live. Its identifier is removed
-- along with the caller's, while explicit dirty increments remain.
theorem enclosingRollback (s : DB) (fresh : ∀ rev ∈ s.live, rev.id < s.nextId)
    (payer to miner : Address) (o : Offer) (extra : List Op) (halt : Halt)
    (left : Nat) (after : DB) (u : Usage)
    (done : nodeTransaction (nodeSnapshot s).2 payer to miner o extra halt left = some (after,u)) :
    nodeRevert after s.nextId =
      some ⟨⟨s.current.journal,after.current.extra⟩,s.live,s.nextId+2⟩ := by
  have next : ∀ rev ∈ (nodeSnapshot s).2.live, rev.id < (nodeSnapshot s).2.nextId := by
    intro rev mem
    rcases List.mem_append.mp mem with old | hit
    · exact Nat.lt_succ_of_lt (fresh _ old)
    obtain rfl := List.mem_singleton.mp hit
    exact Nat.lt_succ_self _
  obtain ⟨extension,count,live⟩ := transactionShape _ next _ _ _ _ _ _ _ _ _ done
  let later : List Revision := if halt = .success then
    [⟨s.nextId+1,(nodePrepaid s.current payer o).journal.entries.length⟩] else []
  have layout : after.live = s.live ++ ⟨s.nextId,s.current.journal.entries.length⟩ :: later := by
    simp [live,nodeSnapshot,later]
  have higher : ∀ r ∈ later, s.nextId < r.id := by
    unfold later
    split <;> simp
  have result := restoreEarlier after s.live ⟨s.nextId,s.current.journal.entries.length⟩
    later s.current.journal layout fresh higher rfl extension
  rw [count] at result
  exact result

end Ghost.AccountJournal

#print axioms Ghost.AccountJournal.frameShape
#print axioms Ghost.AccountJournal.transactionShape
#print axioms Ghost.AccountJournal.enclosingRollback

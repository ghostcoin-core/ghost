import NodeRows

namespace Ghost.Supply

theorem distinct : holders.Nodup := by decide

theorem initialCap : Opening.totalOf wallets holders < 2^255 := by
  unfold Opening.totalOf
  decide

theorem deposited : Branch .fast holders wallets 1 blockOne := by
  refine Branch.append Branch.origin (by decide) ?_ (by decide : producer ∈ holders)
  refine Steps.more (.deposit (payer := sender) (amount := 1000)
    (by decide) (by decide) (by decide)) ?_
  exact Steps.more (.deposit (payer := sender) (amount := Opening.nodeReserve)
    (by decide) (by decide) (by decide)) (.done _)

theorem lockFunds : Move holders blockOne opened := by
  refine Move.lock (entry := lockedSlot) (key := underKey) (by decide)
    (Escrow.opened ?_ ?_) (by decide) (by decide)
  · decide
  · unfold Escrow.Fits
    decide

theorem partialPayment : Move holders opened first := by
  refine Move.slot (pre := []) (suf := []) (entry := lockedSlot)
    (key := underKey) (wallets := opened.accounts) (lost := 0)
    (b := opened.pool) (who := producer) ?_ ?_ (by decide) (.pay 125)
  · unfold Escrow.enabled
    decide
  · decide

theorem chargedOnce : Move holders first charged := by
  refine Move.slot (pre := []) (suf := []) (entry := afterPay)
    (key := underKey) (wallets := first.accounts) (lost := 0)
    (b := first.pool) (who := producer) ?_ ?_ (by decide) (.act request ?_)
  · unfold Escrow.enabled Escrow.Action.request
    decide
  · decide
  · refine ⟨?_, by decide, by decide⟩
    simp only [Escrow.enabled, Escrow.Action.request] <;> decide

theorem retainedReturn : Branch .fast holders wallets 2 returned := by
  refine Branch.append deposited (by decide)
    (.more lockFunds (.more partialPayment (.more chargedOnce (.more ?_ (.done _)))))
    (by decide : producer ∈ holders)
  refine Move.slot (pre := []) (suf := []) (entry := afterFee)
    (key := underKey) (wallets := charged.accounts) (lost := 7)
    (b := charged.pool) (who := producer) ?_ ?_ (by decide) (.replace 860)
  · unfold Escrow.enabled
    decide
  · decide

theorem retainedClose : Branch .fast holders wallets 2 closed := by
  refine Branch.append deposited (by decide)
    (.more lockFunds (.more partialPayment (.more (.discarded _) (.more ?_ (.done _)))))
    (by decide : producer ∈ holders)
  refine Move.slot (pre := []) (suf := []) (entry := afterPay)
    (key := underKey) (wallets := first.accounts) (lost := 0)
    (b := first.pool) (who := producer) ?_ ?_ (by decide) .close
  · unfold Escrow.enabled
    decide
  · decide

theorem compareAfterRollback :
    circulating holders returned = circulating holders closed + 868 ∧
    circulating holders returned + 7 = Opening.totalOf wallets holders + Emission.issued .fast 2 := by
  have a := sameHeight distinct initialCap retainedReturn retainedClose
  have b := (retainedEquation distinct initialCap retainedReturn).2.2
  rw [show returned.retired = 7 by decide, show closed.retired = 875 by decide] at a
  rw [show returned.retired = 7 by decide] at b
  exact ⟨by omega, b⟩

end Ghost.Supply

#print axioms Ghost.Supply.distinct
#print axioms Ghost.Supply.initialCap
#print axioms Ghost.Supply.deposited
#print axioms Ghost.Supply.lockFunds
#print axioms Ghost.Supply.partialPayment
#print axioms Ghost.Supply.chargedOnce
#print axioms Ghost.Supply.retainedReturn
#print axioms Ghost.Supply.retainedClose
#print axioms Ghost.Supply.compareAfterRollback

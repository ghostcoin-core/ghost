import Outstanding
import Examples

namespace Ghost.Stock
open Ghost.Opening Ghost.Supply
set_option maxRecDepth 8192

def committedStock : Inventory := ⟨[1000],1⟩
def heldStock : Inventory := ⟨[],1⟩
def payoutStock : Inventory := ⟨[860],1⟩

theorem seeded : Chain .fast holders wallets 1 blockOne committedStock := by
  refine Chain.next .init (by decide) ?_ (by decide : producer ∈ holders)
  refine Path.more (.fund (payer := sender) (v := 1000) (k := .coinV2)
    (by decide) (by decide) (by decide)) ?_
  exact Path.more (.fund (payer := sender) (v := 0) (k := .dataV2)
    (by decide) (by decide) (by decide)) (.done _ _)

theorem noCharge (s : State) (who : Holder) : hiddenFee s who 0 0 0 = s := by
  have id : credit s.accounts who 0 = s.accounts := by
    funext k
    simp only [credit,updated,Nat.add_zero]
    split
    next eq => rw [eq]
    next => rfl
  simp [hiddenFee,id]

theorem openedStock : Change holders blockOne committedStock opened heldStock := by
  rw [← noCharge opened producer]
  refine Change.lock (entry := lockedSlot) (key := underKey) (input := 1000)
    (change := 0) (by decide) (Escrow.opened ?_ ?_) (by decide)
    (.use [] [] 1 1000 0) (by decide) (by decide) rfl
  · decide
  · unfold Escrow.Fits
    decide

theorem spentPart : Change holders opened heldStock first heldStock := by
  refine Change.slot (pre := []) (suf := []) (entry := lockedSlot)
    (key := underKey) (wallets := opened.accounts) (lost := 0)
    (b := opened.pool) (who := producer) ?_ ?_ (by decide) (.pay 125)
  · unfold Escrow.enabled
    decide
  · decide

theorem afterDebit : Change holders first heldStock charged heldStock := by
  refine Change.slot (pre := []) (suf := []) (entry := afterPay)
    (key := underKey) (wallets := first.accounts) (lost := 0)
    (b := first.pool) (who := producer) ?_ ?_ (by decide) (.act request ?_)
  · unfold Escrow.enabled Escrow.Action.request
    decide
  · decide
  · refine ⟨?_, by decide, by decide⟩
    simp only [Escrow.enabled, Escrow.Action.request] <;> decide

theorem keptCoin : Chain .fast holders wallets 2 returned payoutStock := by
  refine Chain.next seeded (by decide)
    (.more openedStock (.more spentPart (.more afterDebit (.more ?_ (.done _ _)))))
    (by decide : producer ∈ holders)
  refine Change.slot (pre := []) (suf := []) (entry := afterFee)
    (key := underKey) (wallets := charged.accounts) (lost := 7)
    (b := charged.pool) (who := producer) ?_ ?_ (by decide) (.replace 860)
  · unfold Escrow.enabled
    decide
  · decide

theorem noCoin : Chain .fast holders wallets 2 closed heldStock := by
  refine Chain.next seeded (by decide)
    (.more openedStock (.more spentPart (.more (.discarded ..) (.more ?_ (.done _ _)))))
    (by decide : producer ∈ holders)
  refine Change.slot (pre := []) (suf := []) (entry := afterPay)
    (key := underKey) (wallets := first.accounts) (lost := 0)
    (b := first.pool) (who := producer) ?_ ?_ (by decide) .close
  · unfold Escrow.enabled
    decide
  · decide

theorem sameBacking :
    live holders returned payoutStock + 7 = live holders closed heldStock + 875 ∧
    dataHeld payoutStock = nodeReserve ∧ dataHeld heldStock = nodeReserve ∧
    coins payoutStock = 860 ∧ coins heldStock = 0 := by
  exact ⟨sameHeightValue distinct initialCap keptCoin noCoin,by decide⟩

theorem noExtra :
    ¬ Chain .fast holders wallets 2 closed payoutStock := by
  intro bad
  have a := splitPool distinct initialCap bad
  have b := splitPool distinct initialCap noCoin
  have diff := b.symm.trans a
  exact (by decide : ¬ coins heldStock + nodeReserve * heldStock.items =
    coins payoutStock + nodeReserve * payoutStock.items) diff

end Ghost.Stock

#print axioms Ghost.Stock.seeded
#print axioms Ghost.Stock.noCharge
#print axioms Ghost.Stock.openedStock
#print axioms Ghost.Stock.spentPart
#print axioms Ghost.Stock.afterDebit
#print axioms Ghost.Stock.keptCoin
#print axioms Ghost.Stock.noCoin
#print axioms Ghost.Stock.sameBacking
#print axioms Ghost.Stock.noExtra

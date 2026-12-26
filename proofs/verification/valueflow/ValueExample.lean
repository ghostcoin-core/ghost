import ValueCases

namespace Ghost.ValueFlow

open Ghost.Supply (State payMiner privateDeposit testBalances genesis replacePool disburse)
open Ghost.Emission (implementation issued)
open Ghost.Escrow (Slot Request Action step post)

def keys := [payer,payee,miner]
def marker := 0x35 * 2^248
def entry : Slot := ⟨0xa10004,true,0,800,800,3,0,0,0,0,0,0,0,0,0⟩
def actionFee : Action := ⟨0,525,10,7,3⟩
def paid := step entry (.pay 125)
def replaced := step paid (.recommit 150)
def charged := step replaced actionFee.request

def one := payMiner (genesis testBalances) payer (implementation .fast 1)
def two := payMiner
  (privateDeposit (privateDeposit one payer 1000) payer Opening.nodeReserve)
  payee (implementation .fast 2)
def firstOut := payout two payee miner 90 10 3 7
def nextOut := payout firstOut miner miner 90 10 3 7
def locked := replacePool nextOut (Escrow.enter nextOut.pool entry)
  [⟨marker,Escrow.initial entry⟩]
def three := payMiner locked miner (implementation .fast 3)
def touched (s : State) (v : Slot) (r : Request) (a : Opening.Holder) (n loss : Nat) :=
  disburse s (post s.pool v r) [⟨marker,step v r⟩] a n loss
def payState := touched three entry (.pay 125) payee 125 0
def backState := touched payState paid (.recommit 150) payee 0 0
def feeState := touched backState replaced actionFee.request miner 3 7
def four := payMiner feeState payer (implementation .fast 4)
def closed := touched four charged .close miner 0 515
def five := payMiner closed payee (implementation .fast 5)

def firstOps := nodeReward .fast 1 payer
def secondOps := firstOps ++ finish .fast 2 payee (nodeCoinIn payer 1000 ++ nodeDataIn payer)
def thirdOps := secondOps ++ finish .fast 3 miner
  (nodeCoinOut payee miner 90 10 3 ++ nodeCoinOut miner miner 90 10 3 ++ nodeOpen 800)
def fourthOps := thirdOps ++ finish .fast 4 payer
  (nodePay payee 125 ++ (nodeRecommit 150 ++ nodeAction miner 10 3))
def fifthOps := fourthOps ++ finish .fast 5 payee (nodeClose 515)

theorem keySet : keys.Nodup := by decide

theorem initialReward : Chain .fast keys testBalances 1 firstOps one :=
  .append .origin (by decide) (.unmetered (.done _)) (by decide : payer ∈ keys)

theorem bothCommits : Chain .fast keys testBalances 2 secondOps two := by
  refine Chain.append initialReward (by decide) (.unmetered ?_) (by decide : payee ∈ keys)
  refine Program.more (.deposit (payer := payer) (amount := 1000)
    (by decide) (by decide) (by decide)) ?_
  exact Program.more (.deposit (payer := payer) (amount := Opening.nodeReserve)
    (by decide) (by decide) (by decide)) (.done _)

theorem bothPayments : Chain .fast keys testBalances 3 thirdOps three := by
  refine Chain.append bothCommits (by decide)
    (.join (t := nextOut) (.join (t := firstOut) ?_ ?_) (.unmetered ?_))
    (by decide : miner ∈ keys)
  · exact Block.release (to := payee) (miner := miner) (out := 90) (fee := 10)
      (tip := 3) (burn := 7) (by decide) (by decide) (by decide) (by decide)
  · exact Block.release (to := miner) (miner := miner) (out := 90) (fee := 10)
      (tip := 3) (burn := 7) (by decide) (by decide) (by decide) (by decide)
  · refine Program.more (.lock (entry := entry) (key := marker) (by decide)
      (Escrow.opened ?_ ?_) (by decide) (by decide)) (.done _)
    · decide
    · unfold Escrow.Fits
      decide

theorem payPosted : Posted keys three (nodePay payee 125) payState := by
  refine Posted.slot (pre := []) (suf := []) (entry := entry) (key := marker)
    (wallets := three.accounts) (lost := 14) (b := three.pool) (who := payee)
    ?_ (by decide) (by decide) (.pay 125)
  unfold Escrow.enabled
  decide

theorem replacePosted : Posted keys payState (nodeRecommit 150) backState := by
  refine Posted.slot (pre := []) (suf := []) (entry := paid) (key := marker)
    (wallets := payState.accounts) (lost := 14) (b := payState.pool) (who := payee)
    ?_ (by decide) (by decide) (.replace 150)
  unfold Escrow.enabled
  decide

theorem feePosted : Posted keys backState (nodeAction miner 10 3) feeState := by
  refine Posted.slot (pre := []) (suf := []) (entry := replaced) (key := marker)
    (wallets := backState.accounts) (lost := 14) (b := backState.pool) (who := miner)
    ?_ (by decide) (by decide) (.act actionFee ?_)
  · unfold Escrow.enabled Escrow.Action.request
    decide
  · refine ⟨?_,by decide,by decide⟩
    simp only [Escrow.enabled,Escrow.Action.request] <;> decide

theorem allActions : Chain .fast keys testBalances 4 fourthOps four :=
  .append bothPayments (by decide)
    (.unmetered (.more payPosted (.more replacePosted (.more feePosted (.done _)))))
    (by decide : payer ∈ keys)

theorem closePosted : Posted keys four (nodeClose 515) closed := by
  refine Posted.slot (pre := []) (suf := []) (entry := charged) (key := marker)
    (wallets := four.accounts) (lost := 21) (b := four.pool) (who := miner)
    ?_ (by decide) (by decide) .close
  unfold Escrow.enabled
  decide

theorem allPosted : Chain .fast keys testBalances 5 fifthOps five :=
  .append allActions (by decide) (.unmetered (.more closePosted (.done _)))
    (by decide : payee ∈ keys)

theorem expectedLoss : five.retired = 536 := by decide

theorem lastRead : observedWrites.getLast?.map Record.retained = some (sample (view five)) := by
  decide +kernel

#print axioms keySet
#print axioms initialReward
#print axioms bothCommits
#print axioms bothPayments
#print axioms payPosted
#print axioms replacePosted
#print axioms feePosted
#print axioms allActions
#print axioms closePosted
#print axioms allPosted
#print axioms expectedLoss
#print axioms lastRead

end Ghost.ValueFlow

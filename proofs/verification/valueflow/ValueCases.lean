import ValueObserved
import ValueReadback

namespace Ghost.ValueFlow

open Ghost.Opening (Holder)

def payer : Holder := 0x770001
def payee : Holder := 0x880002
def miner : Holder := 0x990003
def sample := read payer payee miner

def casesIn : List Bundle :=
  let deposits := nodeCoinIn payer 1000 ++ nodeDataIn payer
  let first := nodeCoinOut payee miner 90 10 3
  let second := nodeCoinOut miner miner 90 10 3
  let pay := nodePay payee 125
  let back := nodeRecommit 150
  let debit := nodeAction miner 10 3
  [(true,nodeReward .fast 1 payer),
   (false,deposits),(true,deposits),(true,nodeReward .fast 2 payee),
   (false,first ++ second ++ nodeOpen 800),
   (true,first),(true,second),(true,nodeOpen 800),(true,nodeReward .fast 3 miner),
   (false,pay ++ back ++ debit),
   (true,pay),(true,back),(true,debit),(true,nodeReward .fast 4 payer),
   (false,nodeClose 515),(true,nodeClose 515),(true,nodeReward .fast 5 payee)]

theorem genesisRead : sample (observe empty) = observedGenesis := by decide

set_option maxHeartbeats 4000000 in
theorem postedTrace : record inspect sample (observe empty) casesIn = some observedWrites := by
  decide +kernel

theorem actualTrace : record run (sample ∘ observe) empty casesIn = some observedWrites :=
  traceEquiv rfl sample casesIn postedTrace

theorem actualOrders : observedWrites.map Record.ops = casesIn.map Prod.snd :=
  traceInputs _ _ _ _ actualTrace

theorem sampleSize : observedWrites.length = 17 ∧
    (casesIn.filter (fun row => !row.1)).length = 4 := by decide

#print axioms genesisRead
#print axioms postedTrace
#print axioms actualTrace
#print axioms actualOrders
#print axioms sampleSize

end Ghost.ValueFlow

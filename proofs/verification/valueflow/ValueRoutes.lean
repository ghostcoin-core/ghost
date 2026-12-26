import ValueMachine

namespace Ghost.ValueFlow

open Ghost.Opening (Holder)
open Ghost.TotalWords (words)

def nodeCoinIn (payer : Holder) (n : Nat) : List Op :=
  [.post (.credit (words n)), .sub payer n]

def nodeDataIn (payer : Holder) : List Op :=
  [.post (.credit (words Opening.nodeReserve)), .sub payer Opening.nodeReserve]

def nodeCoinOut (to miner : Holder) (out fee tip : Nat) : List Op :=
  [.post (.release (words (out + fee))), .add to out, .add miner tip]

def nodeDataOut (miner : Holder) (tip : Nat) : List Op :=
  [.post (.release (words Opening.nodeReserve)), .add miner tip]

def nodeOpen (out : Nat) : List Op :=
  [.post (.release (words out)), .post (.lock (words out))]

def nodePay (to : Holder) (n : Nat) : List Op :=
  [.post (.take (words n)), .add to n]

def nodeRecommit (n : Nat) : List Op :=
  [.post (.take (words n)), .post (.credit (words n))]

def nodeClose (n : Nat) : List Op :=
  [.post (.take (words n))]

def nodeAction (miner : Holder) (n tip : Nat) : List Op :=
  [.post (.take (words n)), .add miner tip]

def nodePolicyFee (miner : Holder) (fee tip : Nat) : List Op :=
  [.post (.release (words fee)), .add miner tip]

def nodeTransfer (payer to : Holder) (n : Nat) : List Op :=
  [.sub payer n, .add to n]

def nodePurchase (payer : Holder) (o : GasFees.Offer) : List Op :=
  [.sub payer (GasFees.prepay o)]

def nodeRefund (payer miner : Holder) (o : GasFees.Offer) (u : GasFees.Usage) : List Op :=
  [.add payer (GasFees.returnValue o u), .add miner (GasFees.reward o u)]

def nodeReward (p : Emission.Profile) (h : Nat) (miner : Holder) : List Op :=
  [.add miner (Emission.implementation p h)]

end Ghost.ValueFlow

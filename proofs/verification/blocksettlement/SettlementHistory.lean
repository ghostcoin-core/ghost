import SettlementEvents

namespace Ghost.BlockSettlement.Sample

open Ghost.Supply (genesis testBalances)
open Ghost.Opening (totalOf)

theorem distinct : keys.Nodup := by decide

def seed := 16384
def state0 := genesis testBalances

theorem path0 : Path keys seed [] Supply.Observed.genesisHash seed state0 :=
  .start

-- Both branches inherit block one. The second branch's first three
-- blocks are observed as side blocks while its fourth becomes the head.
def state1 := value (frame row1) state0

theorem path1 : Path keys seed [frame row1]
    row1.label row1.storedWork state1 := by
  apply appendEvent path0
  · decide +kernel
  · decide +kernel

theorem observed1 : compared row1 = true ∧ sameAccounts keys state0 state0 row1 = true := by
  decide +kernel

def state2 := value (frame row2) state1

theorem path2 : Path keys seed [frame row1,frame row2]
    row2.label row2.storedWork state2 := by
  apply appendEvent path1
  · decide +kernel
  · decide +kernel

theorem observed2 : compared row2 = true ∧ sameAccounts keys state1 state1 row2 = true := by
  decide +kernel

def state3 := value (frame row3) state2

theorem path3 : Path keys seed [frame row1,frame row2,frame row3]
    row3.label row3.storedWork state3 := by
  apply appendEvent path2
  · decide +kernel
  · decide +kernel

theorem observed3 : compared row3 = true ∧ sameAccounts keys state2 state2 row3 = true := by
  decide +kernel

def state4 := value (frame row4) state3

theorem path4 : Path keys seed [frame row1,frame row2,frame row3,frame row4]
    row4.label row4.storedWork state4 := by
  apply appendEvent path3
  · decide +kernel
  · decide +kernel

theorem observed4 : compared row4 = true ∧ sameAccounts keys state3 state3 row4 = true := by
  decide +kernel

def state5 := value (frame row5) state1

theorem path5 : Path keys seed [frame row1,frame row5]
    row5.label row5.storedWork state5 := by
  apply appendEvent path1
  · decide +kernel
  · decide +kernel

theorem observed5 : compared row5 = true ∧ sameAccounts keys state1 state4 row5 = true := by
  decide +kernel

def state6 := value (frame row6) state5

theorem path6 : Path keys seed [frame row1,frame row5,frame row6]
    row6.label row6.storedWork state6 := by
  apply appendEvent path5
  · decide +kernel
  · decide +kernel

theorem observed6 : compared row6 = true ∧ sameAccounts keys state5 state4 row6 = true := by
  decide +kernel

def state7 := value (frame row7) state6

theorem path7 : Path keys seed [frame row1,frame row5,frame row6,frame row7]
    row7.label row7.storedWork state7 := by
  apply appendEvent path6
  · decide +kernel
  · decide +kernel

theorem observed7 : compared row7 = true ∧ sameAccounts keys state6 state4 row7 = true := by
  decide +kernel

def state8 := value (frame row8) state7

theorem path8 : Path keys seed [frame row1,frame row5,frame row6,frame row7,frame row8]
    row8.label row8.storedWork state8 := by
  apply appendEvent path7
  · decide +kernel
  · decide +kernel

theorem observed8 : compared row8 = true ∧ sameAccounts keys state7 state4 row8 = true := by
  decide +kernel

#print axioms distinct
#print axioms path0
#print axioms path1
#print axioms observed1
#print axioms path2
#print axioms observed2
#print axioms path3
#print axioms observed3
#print axioms path4
#print axioms observed4
#print axioms path5
#print axioms observed5
#print axioms path6
#print axioms observed6
#print axioms path7
#print axioms observed7
#print axioms path8
#print axioms observed8

end Ghost.BlockSettlement.Sample

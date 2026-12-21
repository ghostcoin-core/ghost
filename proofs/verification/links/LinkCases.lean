import MarkerTrace

namespace Ghost.Links
open Opening

def coinPlan : List Plan := [
  (0,256,0), (1,2^256-1,nodeMaxGlobalPosition), (0,1,2),
  (3,255,nodeNoGlobalPosition), (1,2^128,4), (1,257,5),
  (6,2^128-1,6), (5,2^255,7), (3,2,8), (8,2^255+1,9)]

def dataPlan : List Plan := coinPlan.map fun p => (p.1,p.2.1,0)

set_option maxHeartbeats 1500000 in
theorem coins : trace nodeNoGlobalPosition coinRows coinPlan = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem documents : trace 0 dataRows dataPlan = true := by decide +kernel

theorem coinHistory (rows) (mem : rows ∈ coinRows) :
    Realized Spend.coinAccount rows := realizeAll _ coins rows mem

theorem dataHistory (rows) (mem : rows ∈ dataRows) :
    Realized Spend.dataAccount rows := realizeAll _ documents rows mem

theorem recordedComplete (rows) (mem : rows ∈ coinRows ∨ rows ∈ dataRows) :
    let ix := index rows
    ∃ j y n, Walk ix 0 0 j y n ∧ Last ix j y ∧
      (∀ i x, Entry ix i x → ∃ m, m ≤ n ∧ Walk ix 0 0 i x m ∧ Walk ix i x j y (n-m)) := by
  rcases mem with coin | data
  · obtain ⟨_,hist⟩ := coinHistory rows coin
    exact complete hist
  · obtain ⟨_,hist⟩ := dataHistory rows data
    exact complete hist

def beginRows : State := [(0,0,0,0)]
def oneRow : State := [(0,17,1,0),(17,0,0,9)]

theorem sample : step beginRows oneRow 0 17 9 = true := by decide +kernel

end Ghost.Links

#print axioms Ghost.Links.coins
#print axioms Ghost.Links.documents
#print axioms Ghost.Links.coinHistory
#print axioms Ghost.Links.dataHistory
#print axioms Ghost.Links.recordedComplete
#print axioms Ghost.Links.sample

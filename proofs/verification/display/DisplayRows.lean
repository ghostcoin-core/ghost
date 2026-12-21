import CurrentBlock

namespace Ghost.Display

def branch (tip start : Nat) : View := ⟨tip,start,fun n => n + 10⟩

structure Observation where
  was : Status
  step : Round
  now : Status
  receiptsRead : Nat

def observed : List Observation := [
  ⟨(some ⟨100,110⟩), ⟨(some (branch 100 60)), none, false⟩, (some ⟨100,110⟩), 0⟩, -- stay
  ⟨(some ⟨74,84⟩), ⟨(some (branch 100 60)), none, false⟩, (some ⟨74,84⟩), 0⟩, -- retainedEarly
  ⟨(some ⟨98,108⟩), ⟨none, none, false⟩, none, 0⟩, -- noAgreement
  ⟨(some ⟨98,108⟩), ⟨none, none, false⟩, none, 0⟩, -- wrongNetwork
  ⟨(some ⟨98,188⟩), ⟨(some (branch 100 60)), none, false⟩, none, 16⟩, -- lost
  ⟨(some ⟨98,188⟩), ⟨(some (branch 100 60)), (some ⟨99,109⟩), true⟩, (some ⟨99,109⟩), 0⟩, -- lostThenNew
  ⟨(some ⟨96,186⟩), ⟨(some (branch 100 60)), (some ⟨96,106⟩), true⟩, (some ⟨96,106⟩), 0⟩, -- sameHeightNewHash
  ⟨(some ⟨102,112⟩), ⟨(some (branch 100 60)), (some ⟨99,109⟩), true⟩, (some ⟨99,109⟩), 0⟩, -- shorter
  ⟨none, ⟨(some (branch 100 60)), none, false⟩, none, 16⟩, -- tooHigh
  ⟨none, ⟨(some (branch 100 60)), none, false⟩, none, 16⟩, -- beforePin
  ⟨none, ⟨(some (branch 100 60)), none, false⟩, none, 16⟩, -- atPin
  ⟨none, ⟨(some (branch 100 60)), (some ⟨61,71⟩), true⟩, (some ⟨61,71⟩), 0⟩, -- justAfterPin
  ⟨none, ⟨(some (branch 100 60)), (some ⟨100,110⟩), true⟩, (some ⟨100,110⟩), 0⟩, -- atHead
  ⟨none, ⟨(some (branch 100 60)), none, false⟩, none, 16⟩, -- badReceipt
  ⟨none, ⟨(some (branch 100 60)), (some ⟨92,102⟩), true⟩, (some ⟨92,102⟩), 9⟩, -- badThenHint
  ⟨none, ⟨(some (branch 100 60)), (some ⟨100,110⟩), true⟩, (some ⟨100,110⟩), 1⟩, -- firstHint
  ⟨none, ⟨(some (branch 100 60)), (some ⟨85,95⟩), true⟩, (some ⟨85,95⟩), 16⟩, -- lastHint
  ⟨none, ⟨(some (branch 100 60)), none, false⟩, none, 16⟩, -- outsideWindow
  ⟨none, ⟨(some (branch 100 100)), none, false⟩, none, 0⟩, -- emptyWindow
  ⟨none, ⟨(some (branch 100 95)), (some ⟨96,106⟩), true⟩, (some ⟨96,106⟩), 5⟩, -- narrowWindow
  ⟨none, ⟨(some (branch 100 95)), none, false⟩, none, 5⟩, -- nearPin
  ⟨none, ⟨(some (branch 281474976710656 1)), none, false⟩, none, 16⟩, -- oldStart
  ⟨none, ⟨(some (branch 281474976710656 1)), (some ⟨281474976710641,281474976710651⟩), true⟩, (some ⟨281474976710641,281474976710651⟩), 16⟩, -- olderChain
  ⟨none, ⟨(some (branch 100 60)), (some ⟨97,107⟩), false⟩, none, 0⟩, -- badRoot
  ⟨none, ⟨(some (branch 100 60)), (some ⟨98,108⟩), false⟩, none, 0⟩, -- noWork
  ⟨none, ⟨(some (branch 100 60)), (some ⟨93,103⟩), false⟩, none, 0⟩, -- proofFailed
  ⟨none, ⟨(some (branch 100 60)), (some ⟨100,110⟩), false⟩, none, 0⟩, -- tipChanged
  ⟨none, ⟨(some (branch 100 60)), (some ⟨100,110⟩), false⟩, none, 0⟩, -- missingState
  ⟨none, ⟨(some (branch 100 60)), (some ⟨100,110⟩), true⟩, (some ⟨100,110⟩), 0⟩, -- freshState
  ⟨none, ⟨(some (branch 100 60)), (some ⟨99,109⟩), true⟩, (some ⟨99,109⟩), 2⟩ -- noReply
]

end Ghost.Display

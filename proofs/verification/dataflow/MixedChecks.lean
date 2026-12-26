import MixedEvents

namespace Ghost.DataFlow.Sample

def fork := [r1,r2,r3,r4]
def former := fork ++ [r5,r6,r7,r8]
def winning := fork ++ [r9,r10,r11,r12,r13]
def selected := winning ++ [r14,r15,r16,r17,r18,r19,r20]

def firstRead := [s1,s2,s3,s4]
def oldRead := firstRead ++ [s5,s6,s7,s8]
def switchRead := firstRead ++ [s9,s10,s11,s12,s13]
def chosenRead := switchRead ++ [s14,s15,s16,s17,s18,s19,s20]

theorem distinct : keys.Nodup := by decide +kernel
theorem feeBound : seed.base < 2^128 := by decide +kernel

theorem reopened : heads =
    (List.range 8).map (fun i => List.range (i+2)) ++
    (List.range 8).map (fun i => List.range 5 ++ (List.range (i+5)).map (·+9)) := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem priorBranch : view keys payer [] (initial seed) former = some oldRead := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem replacementBranch : view keys payer [] (initial seed) selected = some chosenRead := by
  decide +kernel

theorem priorSound : ∀ s ∈ oldRead, Sound s :=
  (readAll feeBound distinct (by rfl : run keys (initial seed) [] = some (initial seed)) priorBranch).2.2

theorem chosenSound : ∀ s ∈ chosenRead, Sound s :=
  (readAll feeBound distinct (by rfl : run keys (initial seed) [] = some (initial seed)) replacementBranch).2.2

theorem applied : ∃ u, run keys (initial seed) selected = some u :=
  (readAll feeBound distinct (by rfl : run keys (initial seed) [] = some (initial seed)) replacementBranch).1

theorem oldState : ∃ u, run keys (initial seed) former = some u :=
  (readAll feeBound distinct (by rfl : run keys (initial seed) [] = some (initial seed)) priorBranch).1

theorem oldMoney : s8.balances.sum = 53851170186637740090 ∧
    burning former = 75982456145542304 ∧ forfeits former = 461263443032993578 ∧
    s8.hidden = 1000000000000000000 := by decide +kernel

theorem finalMoney : s20.balances.sum = 109743242224143558118 ∧
    burning selected = 95160300427558500 ∧ forfeits selected = 938283557739461043 ∧
    rewards selected = 10258342159833607 ∧ s20.hidden = 0 := by decide +kernel

theorem reordered : s8.coinMarkers = [1,2] ∧ s8.fileMarkers = [1,3] ∧
    s13.coinMarkers = [] ∧ s13.fileMarkers = [1] ∧
    s20.coinMarkers = [1,4,3] ∧ s20.fileMarkers = [1,3,2,4] ∧ s20.coinPositions = [2,3,4] :=
  by decide +kernel

theorem bothKinds : s2.coins = 1 ∧ s2.files = 2 ∧ s2.nonce = 3 ∧
    s2.incoming = 1500000000000000000 ∧ s3.hidden = 2250000000000000000 ∧
    s4.hidden = 2000000000000000000 ∧ s13.hidden = s4.hidden ∧
    s19.hidden = Opening.nodeReserve := by decide +kernel

#print axioms distinct
#print axioms feeBound
#print axioms reopened
#print axioms priorBranch
#print axioms replacementBranch
#print axioms priorSound
#print axioms chosenSound
#print axioms applied
#print axioms oldState
#print axioms oldMoney
#print axioms finalMoney
#print axioms reordered
#print axioms bothKinds

end Ghost.DataFlow.Sample

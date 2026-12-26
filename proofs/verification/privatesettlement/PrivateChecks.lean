import PrivateEvents

namespace Ghost.PrivateSettlement.Sample

def commonRows := [r1,r2,r3,r4]
def former := commonRows ++ [r5,r6]
def heavier := commonRows ++ [r7,r8,r9]
def selected := heavier ++ [r10,r11,r12]

def oldReadings := [s1,s2,s3,s4,s5,s6]
def readings := [s1,s2,s3,s4,s7,s8,s9,s10,s11,s12]

theorem distinct : keys.Nodup := by decide +kernel

theorem headsAfterReopen :
    heads = [[0,1],[0,1,2],[0,1,2,3],[0,1,2,3,4],[0,1,2,3,4,5],[0,1,2,3,4,5,6],
      [0,1,2,3,4,7,8,9],[0,1,2,3,4,7,8,9,10],
      [0,1,2,3,4,7,8,9,10,11],[0,1,2,3,4,7,8,9,10,11,12]] := by decide +kernel

set_option maxRecDepth 8192 in
theorem oldBranch : view keys payer [] (initial seed) former = some oldReadings := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem selectedBranch : view keys payer [] (initial seed) selected = some readings := by
  decide +kernel

theorem priorChecked : ∀ x ∈ oldReadings, x.check :=
  allRead (emptyTrace _ _) oldBranch

theorem selectedChecked : ∀ x ∈ readings, x.check :=
  allRead (emptyTrace _ _) selectedBranch

theorem switched :
    view keys payer [] (initial seed) heavier = some [s1,s2,s3,s4,s7,s8,s9] :=
  firstReads (rs := heavier) (ts := [r10,r11,r12]) selectedBranch

theorem oldState : ∃ s, execute keys (initial seed) former = some s := by
  obtain ⟨s,done,_⟩ := complete oldBranch
  exact ⟨s,done⟩

theorem selectedState : ∃ s, execute keys (initial seed) selected = some s := by
  obtain ⟨s,done,_⟩ := complete selectedBranch
  exact ⟨s,done⟩

#print axioms distinct
#print axioms headsAfterReopen
#print axioms oldBranch
#print axioms selectedBranch
#print axioms priorChecked
#print axioms selectedChecked
#print axioms switched
#print axioms oldState
#print axioms selectedState

end Ghost.PrivateSettlement.Sample

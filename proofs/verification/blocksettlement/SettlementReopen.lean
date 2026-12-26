import SettlementHistory

namespace Ghost.BlockSettlement.Sample

open Ghost.Emission (issued)
open Ghost.Reorganization (walk route)
open Ghost.Opening (Holder totalOf)
open Ghost.ValueFlow (run empty)

def old := [frame row1,frame row2,frame row3,frame row4]
def alternative := [frame row1,frame row5,frame row6,frame row7]
def replacement := alternative ++ [frame row8]

-- Only block numbers and hash equality participate in this parent walk.
-- No transaction-index observations are derived from the empty lists.
def atBlock (e : Event) : HeadPublication.Block := ⟨⟨e.height,e.label⟩,[]⟩

def labels : Reorganization.Labels := ⟨fun b => b.head.hash, fun _ => [], fun _ => 1⟩

def former := [row4,row3,row2,row1].map atBlock
def newer := [row8,row7,row6,row5,row1].map atBlock

def expected : Reorganization.Plan :=
  ⟨atBlock row1,[row4,row3,row2].map atBlock,[row8,row7,row6,row5].map atBlock⟩

theorem parentReads : walk former newer = .ok expected := by decide

theorem selectedHead : forkEvent labels (frame row8) former newer := by
  let x := route labels (projected row8) (walk former newer)
  let outcome := Publication.writeBlockAndSetHead (Import.forward x.pub (Import.expected (input row8)))
  refine ⟨outcome,?_,?_⟩
  · change Import.published (input row8) x.pub = some outcome
    exact (Import.publishIff _ _ _).mpr ⟨((acceptedIff _).mp
      (admitted (e := row8) (by decide +kernel))).1,rfl,rfl⟩
  · rfl

theorem restoredIndex :
    let r := route labels (projected row8) (walk former newer)
    let installs := Publication.writes (Publication.writeBlockAndSetHead r.pub).actions
    installs = [5,6,7,8] ∧ heads.getLast? = some (installs.reverse ++ [row1.label]) := by
  decide +kernel

theorem keepsOld :
    row5.selectedAccounts = row4.accounts ∧ row6.selectedAccounts = row4.accounts ∧
    row7.selectedAccounts = row4.accounts ∧ row8.selectedAccounts = row8.accounts ∧
    row7.storedWork < row4.storedWork ∧ row4.storedWork < row8.storedWork := by decide

theorem chainIndexes : heads =
    [[1],[2,1],[3,2,1],[4,3,2,1],[4,3,2,1],[4,3,2,1],[4,3,2,1],[8,7,6,5,1]] := by decide

theorem firstBalance : row4.accounts.sum + burned old = issued .fast 4 := by
  rw [← sameCandidate observed4.2]
  exact supply distinct path4

theorem nextBalance : row7.accounts.sum + burned alternative = issued .fast 4 := by
  rw [← sameCandidate observed7.2]
  exact supply distinct path7

theorem sameIssuance :
    row4.accounts.sum + burned old = row7.accounts.sum + burned alternative :=
  firstBalance.trans nextBalance.symm

theorem finalBalance : row8.selectedAccounts.sum + burned replacement = issued .fast 5 := by
  rw [keepsOld.2.2.2.1, ← sameCandidate observed8.2]
  exact supply distinct path8

theorem finalMachine :
    ∃ m, run empty (trace replacement) = some m ∧
      keys.map (Ghost.AccountJournal.balances m.accounts) = row8.selectedAccounts ∧
      (∀ q, q ∉ keys → Ghost.AccountJournal.balances m.accounts q = 0) := by
  obtain ⟨m,done,eq,_⟩ := exactRun distinct path8
  refine ⟨m,done,?_,(exactBalances distinct path8 done).2⟩
  rw [eq,keepsOld.2.2.2.1]
  exact sameCandidate observed8.2

theorem exactAmounts :
    burned old = 346092422422528 ∧ burned alternative = 176409864675840 ∧
    burned replacement = 262521612216512 ∧ row8.selectedAccounts.sum = 34617514651886070594 := by
  decide +kernel

#print axioms parentReads
#print axioms selectedHead
#print axioms restoredIndex
#print axioms keepsOld
#print axioms chainIndexes
#print axioms firstBalance
#print axioms nextBalance
#print axioms sameIssuance
#print axioms finalBalance
#print axioms finalMachine
#print axioms exactAmounts

end Ghost.BlockSettlement.Sample

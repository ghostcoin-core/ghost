import FundedCases

namespace Ghost.Opening
namespace Samples

set_option maxHeartbeats 4000000

-- These samples use the first change position in tree zero. Derive
-- each link from independently checked bytes at that position.
theorem followsRecord {i j} (use : SpentChange (pay i) (pay j)) :
    Follow exampleHash (pay i) (pay j) ⟨0,1⟩ 0 (pay j).path := by
  have eq := use.1
  have pos := use.2.1
  have network : (pay i).packet.network = (pay j).packet.network :=
    congrArg Input.network eq
  have leaf : (record (pay i) ⟨0,1⟩).leaf = (pay j).input.commitment exampleHash :=
    (actualChange (coinOutputs i)).1.trans (congrArg (Input.commitment exampleHash) eq)
  refine ⟨coinOutputs i,coinMembers j,rfl,network,by unfold Location.valid; decide,
    pos,traceSized _ _ _ _,?_,?_,?_,?_,?_⟩
  · rw [leaf]
    exact (memberRoot (coinMembers j)).symm
  · rw [pos]; unfold Location.valid; decide
  · rw [pos]; rfl
  · rw [leaf]; exact fun _ _ _ => rfl
  · rw [eq]; exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem bothLinks :
    Follow exampleHash (pay 0) (pay 3) ⟨0,1⟩ 0 (pay 3).path ∧
    Follow exampleHash (pay 1) (pay 4) ⟨0,1⟩ 0 (pay 4).path :=
  ⟨followsRecord exactChange.1,followsRecord exactChange.2⟩

def firstPay : Withdrawal := ⟨pay 1,firstWindow,⟨0,1⟩⟩
def lastPay : Withdrawal := ⟨pay 4,firstWindow,⟨0,2⟩⟩

theorem attestedSeries :
    withdrawals fundedFrame paymentsLog = [firstPay,lastPay] ∧
    Connected exampleHash firstPay [lastPay] 0 := by
  refine ⟨rfl,Connected.more bothLinks.2 ?_⟩
  have finished : lastPay.item.change = 0 := charges.2.2.2.2.2.2.2.2.1
  rw [← finished]
  exact .last _ (coinOutputs 4)

theorem recordedLeaf :
    depositCoin.call.request = .deposit firstPay.item.kind
      (originalLeaf exampleHash depositCoin.terms firstPay.item.kind (decoded 0).fp) := by
  have eq : originalLeaf exampleHash depositCoin.terms firstPay.item.kind (decoded 0).fp =
      coinOrigin.recorded := (reportedExamples 0).2.2.2.1
  rw [eq]
  have copy : Sample.packed (partCase.output 120) = coinOrigin.recorded := by
    funext i; revert i; decide +kernel
  exact congrArg (Request.deposit .coinV2) copy

theorem checkedChain : CallsChecked exampleHash watched (paymentsLog.map Operation.call) := by
  intro c mem
  simp only [paymentsLog,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact exampleDepositChecked _
  all_goals exact installmentChecked checkedRows.1 _ _ _

-- Instantiate the general deposit theorem on the same projected
-- journal that includes the failed, discarded and duplicate attempts.
theorem fullProjection :
    let wins := withdrawals fundedFrame paymentsLog
    let debit := payouts wins + tips wins + volume retiredBy fundedFrame paymentsLog
    (afterPhase 1).accounts sender + debit = (funds fundedFrame).accounts sender ∧
    (afterPhase 1).incoming = (funds fundedFrame).incoming + debit ∧
    debit = (pay 1).input.value := by
  exact fromDeposit (a := depositCoin) (ops := paymentsLog.tail)
    checkedChain cashBacked cashCovered recordedLeaf rfl paymentOrigin
    attestedSeries.1 attestedSeries.2

end Samples

end Ghost.Opening
#print axioms Ghost.Opening.Samples.followsRecord
#print axioms Ghost.Opening.Samples.bothLinks
#print axioms Ghost.Opening.Samples.attestedSeries
#print axioms Ghost.Opening.Samples.recordedLeaf
#print axioms Ghost.Opening.Samples.checkedChain
#print axioms Ghost.Opening.Samples.fullProjection

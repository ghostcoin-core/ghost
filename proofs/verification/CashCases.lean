import CashChain
import JournalCases

namespace Ghost.Opening
open Journal
namespace Samples

-- A single funded coin. The beneficiary is deliberately the account
-- that receives both payouts. Credits are explicit independently
-- calculated final words, including the second credit to one account.
def payee : Holder := 0x1111111111111111111111111111111111111111
def sender : Holder := 0x2222222222222222222222222222222222222222
def firstWindow : Terms := ⟨sender,payee,10^18,10^9,10^9⟩

def fundedFrame : Frame Notice :=
  ⟨⟨fun k => if k = .balance sender then storeWord (10^18) else 0,
    fun _ => [],0⟩,[]⟩

def depositCoin : Operation :=
  ⟨⟨.deposit .coinV2 (Sample.packed (partCase.output 120)),1,⟨0,0⟩,
    fun p => match p with
    | .creditTotal => [.put (.storage counterIn) (storeWord (10^18))]
    | .debitSender => [.put (.balance sender) 0]
    | _ => [],fun _ => false,true,true⟩,firstWindow⟩

def installments (second : Bool) (failed discard : Bool) : Operation :=
  let u := if second then pay 4 else pay 1
  let record := request u (if second then 3 else 2) failed discard
  let total := if second then 10^18 else 532937268942836272
  let first := if second then 937119759290948936 else 500000000000000000
  let last := if second then 940114056467570416 else 502994297176621480
  let edits := fun p => match p with
    | Phase.debitTotal => [Edit.put (.storage counterOut) (storeWord total)]
    | Phase.payRecipient => [.put (.balance payee) (storeWord first)]
    | Phase.tipMiner => [.put (.balance payee) (storeWord last)]
    | _ => []
  ⟨{ record with other := edits, position := ⟨0,if second then 2 else 1⟩ },firstWindow⟩

def paymentsLog :=
  [depositCoin,installments false true false,installments false false true,
   installments false false false,installments false false false,installments true false false]

def afterPhase (n : Nat) := funds (lastFrame fundedFrame (paymentsLog.take n))

theorem refundAndRetry :
    (afterPhase 1).accounts sender = 0 ∧ (afterPhase 1).incoming = 10^18 ∧
    (afterPhase 2).outgoing = 0 ∧ (afterPhase 2).accounts payee = 0 ∧
    (afterPhase 3).outgoing = 0 ∧ (afterPhase 3).accounts payee = 0 ∧
    (afterPhase 4).accounts payee = 502994297176621480 ∧
    (afterPhase 5).accounts payee = 502994297176621480 ∧
    (afterPhase 6).accounts payee = 940114056467570416 ∧ (afterPhase 6).outgoing = 10^18 ∧
    volume retiredBy fundedFrame paymentsLog = 59885943532429584 := by decide +kernel

def tracked (f : Frame Notice) (a : Operation) :=
  a.ready f [sender,payee]

theorem coversDeposit : tracked fundedFrame depositCoin := by
  intro _
  constructor
  · simp only [depositCoin,Request.program,coinDeposit,Posted]
    decide +kernel
  · change CanLock (funds fundedFrame) [sender,payee] firstWindow .coinV2
    constructor <;> decide +kernel

def afterCalls (n : Nat) := lastFrame fundedFrame (paymentsLog.take n)

theorem coversFirst : tracked (afterCalls 3) (installments false false false) := by
  intro _
  constructor
  · change Posted firstWindow _ _ coinSpend
    simp only [coinSpend,Posted]
    decide +kernel
  · change CanPay (funds (afterCalls 3)) [sender,payee] firstWindow (pay 1)
    constructor
    · decide +kernel
    · decide +kernel
    · constructor <;> decide +kernel
    · decide +kernel
theorem coversSecond : tracked (afterCalls 5) (installments true false false) := by
  intro _
  constructor
  · change Posted firstWindow _ _ coinSpend
    simp only [coinSpend,Posted]
    decide +kernel
  · change CanPay (funds (afterCalls 5)) [sender,payee] firstWindow (pay 4)
    constructor
    · decide +kernel
    · decide +kernel
    · constructor <;> decide +kernel
    · decide +kernel

theorem cashCovered : Covered [sender,payee] fundedFrame paymentsLog := by
  refine ⟨coversDeposit,?_,?_,coversFirst,?_,coversSecond,trivial⟩
  all_goals
    intro flag
    have refuse : false = true := flag
    contradiction

theorem cashBacked : Backed (funds fundedFrame) [sender,payee] 0 := by
  constructor
  · decide +kernel
  · unfold Book.valid
    decide +kernel
  · decide +kernel

theorem installmentChecked {K} (valid : ∀ i, Verified K (pay i))
    (second stop discard : Bool) :
    Call.Checked K watched (installments second stop discard).call := by
  let u := if second then pay 4 else pay 1
  have ok : Verified K u := by cases second <;> exact valid _
  have k := checks ok (if second then 3 else 2) stop discard
  refine ⟨⟨k.1.1,?_⟩,k.2⟩
  intro phase edit mem
  cases phase <;> simp only [Call.set,installments,List.mem_singleton,List.not_mem_nil] at mem <;>
    try contradiction
  all_goals subst edit
  · exact unrelated watched _ _ _ (.inr (.inr rfl))
  all_goals trivial

theorem exampleDepositChecked (K : Hash) :
    Call.Checked K watched depositCoin.call := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p eq
    contradiction
  · intro phase edit mem
    cases phase <;> simp only [Call.set,depositCoin,List.mem_singleton,List.not_mem_nil] at mem <;>
      try contradiction
    all_goals subst edit
    · exact unrelated watched _ _ _ (.inr (.inr rfl))
    · trivial
  · intro u eq
    contradiction

theorem creditsInjected :
    ∃ K, CallsChecked K watched (paymentsLog.map Operation.call) ∧
      Covered [sender,payee] fundedFrame paymentsLog ∧
      (withdrawals fundedFrame paymentsLog).length = 2 := by
  obtain ⟨K,coins,_⟩ := allReachable
  refine ⟨K,?_,cashCovered,by decide +kernel⟩
  intro c mem
  simp only [paymentsLog,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact exampleDepositChecked K
  all_goals exact installmentChecked coins _ _ _

theorem sameAccount :
    (afterPhase 6).accounts payee + volume retiredBy fundedFrame paymentsLog = 10^18 ∧
    (afterPhase 6).incoming = (afterPhase 6).outgoing ∧
    (afterPhase 6).accounts sender = 0 := by decide +kernel

theorem dataNoPayout : ∀ b,
    let u := act b
    let m : Money := ⟨nodeReserve,0,fun _ => 0⟩
    let last := settle firstWindow (.spend u) m (Request.program (.spend u))
    last.accounts (destination u) = 0 ∧ last.accounts payee = 2962622518893326 ∧
    last.outgoing = nodeReserve ∧ u.forfeit = 217411152292173422 ∧
    last.accounts payee + firstWindow.removed u = nodeReserve := by decide +kernel

end Samples

end Ghost.Opening
#print axioms Ghost.Opening.Samples.refundAndRetry
#print axioms Ghost.Opening.Samples.coversDeposit
#print axioms Ghost.Opening.Samples.coversFirst
#print axioms Ghost.Opening.Samples.coversSecond
#print axioms Ghost.Opening.Samples.cashCovered
#print axioms Ghost.Opening.Samples.cashBacked
#print axioms Ghost.Opening.Samples.installmentChecked
#print axioms Ghost.Opening.Samples.exampleDepositChecked
#print axioms Ghost.Opening.Samples.creditsInjected
#print axioms Ghost.Opening.Samples.sameAccount
#print axioms Ghost.Opening.Samples.dataNoPayout

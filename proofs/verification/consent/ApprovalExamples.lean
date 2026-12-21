import Submission
import SubmissionRows

namespace Ghost.Approval

def repeated (n : Nat) (x : UInt8) : Bytes := List.replicate n x

def request (o : Offer) : Intent :=
  ⟨o,91,repeated 32 1,repeated 20 2,repeated 20 3,[0,3] ++ repeated 444 4⟩

def session (r : Intent) : Connection :=
  ⟨1,2,r.to,r.terms.amount,3,4,r.account⟩

def attempts (r : Intent) (scenario : Scenario) : Observations :=
  let c := session r
  let gone := {c with view := 0}
  let t : Observations := ⟨c,c,c,c,c,c⟩
  match scenario with
  | .cancelPrompt => {t with afterPrompt := gone}
  | .cancelReturn => {t with afterReply := gone}
  | .cancelVerify => {t with afterCheck := gone}
  | .cancelSend => {t with beforeSend := gone}
  | .anAccountChange => {t with afterReply := {c with wallet := 7}}
  | .aProviderChange => {t with afterReply := {c with connector := 7}}
  | _ => t

def good : Response := ⟨repeated 20 2,repeated 32 5,repeated 3 6⟩

def response : Scenario → Option Response
  | .walletRefused => none
  | .wrongSender => some {good with sender := repeated 20 7}
  | .wrongHash => some {good with reported := repeated 31 5}
  | .empty => some {good with snapshot := []}
  | .oversize => some {good with snapshot := repeated 16385 6}
  | _ => some good

def checking (r : Intent) (scenario : Scenario) : Verify := fun _ _ _ =>
  match scenario with
  | .changed => none
  | .wrongCheck => some ⟨r.account,expected r,repeated 32 55⟩
  | _ => some ⟨r.account,expected r,good.reported⟩

def answer : Scenario → Reply
  | .lookupFail => .lost false
  | .lookupFound => .lost true
  | .unknownAnswer => .returned (repeated 32 99)
  | _ => .returned good.reported

def replay (scenario : Scenario) (o : Offer) :=
  let r := request o
  release r (attempts r scenario) (checking r scenario) (response scenario) (answer scenario)

def sameResult (row : Scenario × Offer × Nat × Nat × Bool × Bool) : Bool :=
  let (s,o,n,q,localId,wait) := row
  let out := replay s o
  out.submissions.length == n && out.lookup.toList.length == q && out.localId.isSome == localId &&
    out.waitForReceipt == wait

theorem observed :
    browser.length = 26 ∧ browser.all sameResult = true := by decide +kernel

def boundary : Offer := ⟨10^18,4,436744,9000000000,2000000000,10^18+10^16⟩

theorem atLimit : Allowed boundary ∧ ceiling boundary = 10^16 ∧
    gas boundary = 500000 ∧ price boundary = 20000000000 := by decide

theorem extraUnit :
    ¬Allowed {boundary with requestedTip := 1999999999,base := 9000000001} ∧
    ¬Allowed {boundary with estimate := 436745} ∧
    ¬Allowed {boundary with balance := boundary.balance-1} := by decide

theorem fullNonce : ¬Allowed {boundary with nonce := 2^64-1} ∧
    Allowed {boundary with nonce := 2^64-2} := by decide

theorem paidExample : replay .exactCost boundary =
    ⟨[good.snapshot],none,some good.reported,true⟩ := by decide +kernel

theorem uncertainExample : replay .lookupFail boundary =
    ⟨[good.snapshot],some good.reported,some good.reported,false⟩ := by decide +kernel

theorem refusedExample : replay .cancelSend boundary = stopped ∧
    replay .wrongCheck boundary = stopped ∧ replay .changed boundary = stopped := by decide +kernel

end Ghost.Approval

#print axioms Ghost.Approval.observed
#print axioms Ghost.Approval.atLimit
#print axioms Ghost.Approval.extraUnit
#print axioms Ghost.Approval.fullNonce
#print axioms Ghost.Approval.paidExample
#print axioms Ghost.Approval.uncertainExample
#print axioms Ghost.Approval.refusedExample

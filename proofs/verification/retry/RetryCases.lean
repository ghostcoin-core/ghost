import RetryHistory
import SelectedPayment
import RetryRows

namespace Ghost.Retry

def sample : Coin := ⟨1,23,11,100⟩

def reply (r : Response) (elapsed := 0) (ok := true) (age := 2) (span := 1023) : Event :=
  .response ⟨true,true,span,r,elapsed,ok,age⟩

def again := reply .moved
def receipt := reply .receipt
def fee := reply .repriced

-- Before the second proof can be built its restore must pass pinning.
def changed (c : Coin) : List Event :=
  [fee,if (prepare 30 (some sample) ⟨c,6⟩).isSome then receipt else .done]

def schedule : Scenario → List Event
  | .success => [receipt]
  | .lateSuccess => [again,again,again,again,receipt]
  | .newProof => [again,again,again,again,again,receipt]
  | .twoFees => [fee,fee,receipt]
  | .lastFee => [fee,fee,fee,receipt]
  | .lost => [reply .otherError,receipt]
  | .wrong => [reply .wrongIdentifier,receipt]
  | .released => [reply .released,receipt]
  | .oldPin => [reply .receipt 0 true 2 1024]
  | .expired => [.expire,receipt]
  | .lateFee => [reply .moved 0 false,receipt]
  | .stale => [reply .moved 0 true 35,receipt]
  | .atDepth => [reply .moved 0 true 34,receipt]
  | .timeout => [reply .moved 600000,receipt]
  | .tooMuch => [if (prepare 96 none ⟨sample,5⟩).isSome then receipt else .done]
  | .otherTree => changed {sample with tree := 2}
  | .otherIndex => changed {sample with position := 24}
  | .otherNumber => changed {sample with number := 12}
  | .otherAmount => changed {sample with amount := 101}
  | .spent => [fee,.done]
  | .change => changed ⟨1,24,12,65⟩

def sent (scenario : Scenario) :=
  (transmissions initial (schedule scenario)).map Dispatch.proof

theorem replayed : observed.length = 21 ∧ observed.all (fun row => sent row.1 == row.2) = true := by
  decide +kernel

theorem lastAttempt : sent .lateSuccess = [0,0,0,0,0] ∧
    sent .newProof = [0,0,0,0,0,1] := by decide

theorem noChange : sent .change = [0] ∧ sent .spent = [0] ∧
    sent .otherTree = [0] ∧ sent .otherIndex = [0] := by decide

theorem noBroadcast : sent .oldPin = [] ∧ sent .tooMuch = [] := by decide

theorem newWindow : sent .twoFees = [0,1,2] ∧ sent .lastFee = [0,1,2] ∧
    sent .expired = [1] := by decide

theorem noAutomaticRetry : sent .wrong = [0] ∧ sent .lost = [0] := by decide

end Ghost.Retry

#print axioms Ghost.Retry.replayed
#print axioms Ghost.Retry.lastAttempt
#print axioms Ghost.Retry.noChange
#print axioms Ghost.Retry.noBroadcast
#print axioms Ghost.Retry.newWindow
#print axioms Ghost.Retry.noAutomaticRetry

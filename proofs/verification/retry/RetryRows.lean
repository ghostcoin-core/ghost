-- Proof numbers sent by the production retry loop with synthetic responses.
namespace Ghost.Retry

inductive Scenario where
  | success
  | lateSuccess
  | newProof
  | twoFees
  | lastFee
  | lost
  | wrong
  | released
  | oldPin
  | expired
  | lateFee
  | stale
  | atDepth
  | timeout
  | tooMuch
  | otherTree
  | otherIndex
  | otherNumber
  | otherAmount
  | spent
  | change
  deriving DecidableEq

def observed : List (Scenario × List Nat) := [
  (.success,[0]),
  (.lateSuccess,[0,0,0,0,0]),
  (.newProof,[0,0,0,0,0,1]),
  (.twoFees,[0,1,2]),
  (.lastFee,[0,1,2]),
  (.lost,[0]),
  (.wrong,[0]),
  (.released,[0,0]),
  (.oldPin,[]),
  (.expired,[1]),
  (.lateFee,[0,1]),
  (.stale,[0,1]),
  (.atDepth,[0,0]),
  (.timeout,[0]),
  (.tooMuch,[]),
  (.otherTree,[0]),
  (.otherIndex,[0]),
  (.otherNumber,[0]),
  (.otherAmount,[0]),
  (.spent,[0]),
  (.change,[0])]

end Ghost.Retry

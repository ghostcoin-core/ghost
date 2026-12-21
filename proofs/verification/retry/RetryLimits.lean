-- Checked against the production defaults in the browser.
namespace Ghost.Retry

def feeLimit : Nat := 3
def movementLimit : Nat := 200
def sendsPerProof : Nat := 5
def movingMillis : Nat := 600000
def maxRootAge : Nat := 34
def checkpointSpan : Nat := 1024

end Ghost.Retry

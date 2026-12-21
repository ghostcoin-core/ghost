-- Limits read from the browser modules.
namespace Ghost.Approval

def extraGas : Nat := 63256
def gasCap : Nat := 500000
def priorityCap : Nat := 2000000000
def feeCap : Nat := 10000000000000000
def envelopeCap : Nat := 16384
def dataLength : Nat := 446
def maxAmount : Nat := 79228162514264337593543950335

end Ghost.Approval

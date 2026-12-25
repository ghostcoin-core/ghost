-- Derived from the pinned ghost-node RandomX, ghostrules, header, and gas-limit sources.
namespace Ghost.RandomX

def defaultEpochBits : Nat := 13
def defaultEpochLength : Nat := 8192
def defaultKeyLagBits : Nat := 8
def defaultKeyLag : Nat := 256
def maxCaches : Nat := 3
def maxRecentKeys : Nat := 2
def keyMemoSize : Nat := 32768

def maxTimestampBits : Nat := 63
def maxTimestamp : Nat := 2 ^ maxTimestampBits
def maxUint256 : Nat := 2 ^ 256 - 1
def futureDrift : Nat := 30
def fastBlockTime : Nat := 30
def slowBlockTime : Nat := 60
def asertHalfLife : Nat := 3600
def fastStartDifficulty : Nat := 2 ^ 24
def slowStartDifficulty : Nat := 2 ^ 25
def minDifficulty : Nat := 2 ^ 17

def maxBlockGasLimit : Nat := 30000000
def minBlockGasLimit : Nat := 28000000
def gasLimitBoundDivisor : Nat := 1024
def minGasLimit : Nat := 5000
def maxExtraDataSize : Nat := 32
def elasticityMultiplier : Nat := 2
def baseFeeChangeDenominator : Nat := 8
def initialBaseFee : Nat := 1000000000

def ghostHeaderItems : Nat := 23
def treeHeaderItems : Nat := 19
def ghostFieldCount : Nat := 7
def sealHashBytes : Nat := 32
def nonceBytes : Nat := 8
def sealInputBytes : Nat := sealHashBytes + nonceBytes

end Ghost.RandomX

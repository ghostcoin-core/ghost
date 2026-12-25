-- Generated from live node executions by record_test.go.
import TypeGate
import Schemes
import Precompiles

namespace Ghost.TxGate

def observedTxTypes : List (Nat × Bool × Bool) := [
  (0x00, false, true),
  (0x01, false, true),
  (0x02, false, true),
  (0x03, false, true),
  (0x50, true, false),
  (0x51, true, false),
  (0x52, true, false),
  (0x53, true, false),
  (0x54, true, false),
  (0x55, true, false),
  (0x56, true, false),
  (0x57, true, false),
  (0x58, false, false)
]

def observedTypedBytesChecked : Nat := 128
def observedSetCodeDecodeRefused : Bool := true
def observedNonAccountSendersRefused : Nat := 12

def observedSchemesChecked : Nat := 65536
def observedSchemes : List (Nat × Bool × Nat × Nat × Nat × Nat) := [
  (0, false, 0, 0, 0, 0),
  (1, true, 1312, 2420, 3000, 1),
  (2, true, 32, 7856, 12000, 2),
  (3, true, 1344, 2420, 3000, 3),
  (4, true, 1344, 7856, 12000, 3),
  (5, false, 0, 0, 0, 5),
  (65535, false, 0, 0, 0, 65535)
]
def observedRescueIdentityMatches : Bool := true

def observedSunset : List (Option Nat × Nat × Nat × Bool) := [
  (none, 0, 1, true),
  (none, 0, 2, true),
  (none, 0, 3, true),
  (none, 0, 4, true),
  (none, 99, 1, true),
  (none, 99, 2, true),
  (none, 99, 3, true),
  (none, 99, 4, true),
  (none, 100, 1, true),
  (none, 100, 2, true),
  (none, 100, 3, true),
  (none, 100, 4, true),
  (none, 101, 1, true),
  (none, 101, 2, true),
  (none, 101, 3, true),
  (none, 101, 4, true),
  (some 100, 0, 1, true),
  (some 100, 0, 2, true),
  (some 100, 0, 3, true),
  (some 100, 0, 4, true),
  (some 100, 99, 1, true),
  (some 100, 99, 2, true),
  (some 100, 99, 3, true),
  (some 100, 99, 4, true),
  (some 100, 100, 1, true),
  (some 100, 100, 2, true),
  (some 100, 100, 3, false),
  (some 100, 100, 4, true),
  (some 100, 101, 1, true),
  (some 100, 101, 2, true),
  (some 100, 101, 3, false),
  (some 100, 101, 4, true),
  (some 100, 1000, 1, true),
  (some 100, 1000, 2, true),
  (some 100, 1000, 3, false),
  (some 100, 1000, 4, true)
]

def observedSigHashSeparated : Bool := true

def observedReveals : List (Nat × Nat × Bool × Option RevealLayout × Nat) := [
  (1638747, 1, true, some .v1, 26333252),
  (1638987, 2, false, some .v2, 26614792),
  (1638747, 2, true, none, 0),
  (1638987, 1, false, none, 0),
  (1638987, 2, true, none, 0),
  (1638748, 1, true, none, 0)
]

def observedSigVerify : List (Nat × List Nat × Nat × Nat) := [
  (0, [97,112,112,47,115,105,103,47,118,49], 2, 0),
  (1, [97,112,112,47,115,105,103,47,118,49], 0, 3004),
  (2, [97,112,112,47,115,105,103,47,118,49], 2, 0),
  (3, [97,112,112,47,115,105,103,47,118,49], 2, 0),
  (4, [97,112,112,47,115,105,103,47,118,49], 2, 0),
  (1, [], 0, 3004),
  (1, [103,104,111,115,116,47,116,120], 0, 3004),
  (1, [103,104,111,115,116,47,116,120,47], 3, 0),
  (1, [103,104,111,115,116,47,116,120,47,118,49], 3, 0),
  (1, [103,104,111,115,116,47,116,120,47,101,120,116,114,97], 3, 0)
]
def observedSigVerifyLiveValid : Bool := true

def observedChecker : List (CheckerRequest × Option Nat × Nat × CheckerOutcome × Bool) := [
  (⟨.staticCall, 0, true, 1, 1, 1411169, 6, 1000000, .accepted⟩, some 1, 437700, .ok, false),
  (⟨.call, 0, true, 1, 1, 1411169, 6, 1000000, .accepted⟩, some 1, 437700, .ok, false),
  (⟨.staticCall, 0, true, 1, 1, 1411169, 6, 1000000, .rejected⟩, some 0, 437700, .ok, false),
  (⟨.staticCall, 0, false, 1, 1, 1411169, 6, 1000000, .accepted⟩, none, 437700, .reverted, false),
  (⟨.call, 1, true, 1, 1, 1411169, 6, 1000000, .accepted⟩, none, 437700, .reverted, false),
  (⟨.callCode, 0, true, 1, 1, 1411169, 6, 1000000, .accepted⟩, none, 437700, .reverted, false),
  (⟨.delegateCall, 0, true, 1, 1, 1411169, 6, 1000000, .accepted⟩, none, 437700, .reverted, false),
  (⟨.staticCall, 0, true, 1, 1, 1411169, 5, 1000000, .accepted⟩, none, 437700, .reverted, false),
  (⟨.staticCall, 0, true, 1, 1, 1411169, 6, 562299, .accepted⟩, none, 0, .outOfGas, false),
  (⟨.staticCall, 0, true, 1, 1, 1411169, 6, 1000000, .noVerifier⟩, none, 0, .reverted, true),
  (⟨.staticCall, 0, true, 1, 1, 1411169, 6, 1000000, .unsupported⟩, none, 0, .reverted, true),
  (⟨.staticCall, 0, true, 1, 1, 1411169, 6, 1000000, .verifierPanic⟩, none, 0, .reverted, true),
  (⟨.staticCall, 0, true, 1, 1, 1411169, 6, 1000000, .verifierPanic⟩, none, 0, .reverted, true)
]
def observedCheckerBalancesPreserved : Bool := true
def observedCheckerSticky : Bool := true

def observedFactory : List (FactoryRequest × FactoryOutcome × Bool) := [
  (⟨.call, 0, false, 57, true, 0x1aae637cc5d0089d94430c80a945540cb35d2ab1, false, [], false, true, true⟩, .ok, true),
  (⟨.call, 1, false, 57, true, 0x696a8b567d60a9fa09158a9d96f954ee08f58e6d, false, [], false, true, true⟩, .errFactoryValue, false),
  (⟨.staticCall, 0, false, 57, true, 0x5b41370aea9acd358ac70e6647012ff55a858dda, false, [], false, true, true⟩, .errFactoryCall, false),
  (⟨.callCode, 0, false, 57, true, 0x6227e2d1f1eefe75ea8945ecac21f78578932e04, false, [], false, true, true⟩, .errFactoryCall, false),
  (⟨.delegateCall, 0, false, 57, true, 0x30197120e4d115046b054f5fc135a71e8953432b, false, [], false, true, true⟩, .errFactoryCall, false),
  (⟨.call, 0, true, 57, true, 0x22e6e537f6cb505a0730bc752481fb23e45113f7, false, [], false, true, true⟩, .errWriteProtection, false),
  (⟨.call, 0, false, 16, true, 0x5c9f5a6f3cc207cf73f37f32954a9777ef7a658f, false, [], false, true, true⟩, .errShortInput, false),
  (⟨.call, 0, false, 73, true, 0x10cf0748aeedb6aad824432ca00fdcf1f9335e6, false, [codeCALL], false, true, true⟩, .errFrozenOpcode, false),
  (⟨.call, 0, false, 71, true, 0xb9a92765d555f77508ccf391a6c1dd0f5c0e35a7, false, [codeSTATICCALL], false, true, true⟩, .errFrozenOpcode, false),
  (⟨.call, 0, false, 65, true, 0x8efc56b93cc3c64221cc9fddc4e936e919484e27, false, [codeCREATE], false, true, true⟩, .errFrozenOpcode, false),
  (⟨.call, 0, false, 57, true, 0x47787783163ae312d34ab035db03ae735cf01875, true, [], false, true, true⟩, .errCollision, false)
]

def observedReserved : List (Nat × Bool) := [
  (0x0, true),
  (0x51, true),
  (0x60, true),
  (0x61, true),
  (0x62, true),
  (0xffff, true),
  (0x10000, false),
  (0x67686f7374000000000000000000000000000009, true),
  (0x67686f7374000000000000000000000000000008, true),
  (0x67686f737400000000000000000000000000000a, true),
  (0x67686f7374000000000000000000000000000005, true),
  (0x67686f737400000000000000000000000000000b, true),
  (0xc0ffee01, false)
]

end Ghost.TxGate

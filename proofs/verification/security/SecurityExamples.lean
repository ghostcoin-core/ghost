import CoinSecurity
import PrivacyGame
import DataPolicySecurity
import BranchSecurity

namespace Ghost.Security.Examples

open Ghost.Security
open Ghost.Security.Coin
open Ghost.Security.Privacy
open Ghost.Security.DataPolicy
open Ghost.Security.Branch

/-! ### Exact rational arithmetic witnesses (zero floating-point) -/

theorem nonce_collision_zero : Adv.eqv (nonceCollision 0) Adv.zero :=
  Adv.birthday_zero Pins.noteNonceRandomBits

theorem nonce_collision_one : Adv.eqv (nonceCollision 1) Adv.zero :=
  Adv.birthday_one Pins.noteNonceRandomBits

theorem nonce_collision_two : Adv.eqv (nonceCollision 2) (Adv.pow2Inv 72) :=
  Adv.birthday_two Pins.noteNonceRandomBits

theorem nonce_collision_1000_bound :
    nonceCollision 1000 < Adv.pow2Inv 52 := by decide

theorem s1_sample_bound :
    s1Bound sampleAssumptions < Adv.pow2Inv 79 := by decide

theorem s4_sample_bound_q16 :
    s4Bound sampleAssumptions 16 < Adv.pow2Inv 64 := by decide

theorem b3_sample_bound_1000 :
    b3BranchBound sampleAssumptions 1000 < Adv.pow2Inv 69 := by decide

theorem r3_sample_bound :
    r3Bound sampleAssumptions < Adv.pow2Inv 63 := by decide

/-! ### Guard A2 positive boundary witnesses -/

def sampleGuardSlot : GuardSlot where
  openHeight := 1000
  openTime := 1700000000
  remaining := 5000000000000000000
  dest := 42
  isOpen := true

theorem guard_release_exact_floor :
    guardReleaseValid sampleGuardSlot 9640 1700259200 5000000000000000000 42 = true := by
  decide

theorem guard_cancel_exact_recommit :
    guardCancelValid sampleGuardSlot true 100000000000000000 4900000000000000000 = true := by
  decide

/-! ### R4 account-authorization boundary witnesses -/

def sampleR4Mldsa : R4AccountCheck where
  keyHashTag := Pins.tagMldsaKeyHash
  regKeyHash := 777
  circuitTr := 777
  recordedScheme := Pins.schemeMldsa44
  declaredScheme := Pins.schemeMldsa44
  sunsetHeight := some 500000
  blockHeight := 600000

def sampleR4HybridBefore : R4AccountCheck where
  keyHashTag := Pins.tagMldsaKeyHash
  regKeyHash := 888
  circuitTr := 888
  recordedScheme := Pins.schemeHybridMl
  declaredScheme := Pins.schemeHybridMl
  sunsetHeight := some 500000
  blockHeight := 499999

def sampleR4HybridAtSunset : R4AccountCheck where
  keyHashTag := Pins.tagMldsaKeyHash
  regKeyHash := 888
  circuitTr := 888
  recordedScheme := Pins.schemeHybridMl
  declaredScheme := Pins.schemeHybridMl
  sunsetHeight := some 500000
  blockHeight := 500000

theorem r4_mldsa_after_sunset : r4Authorized sampleR4Mldsa = true := by decide

theorem r4_hybrid_before_sunset : r4Authorized sampleR4HybridBefore = true := by decide

theorem r4_hybrid_blocked_at_sunset : r4Authorized sampleR4HybridAtSunset = false := by decide

/-! ### B3 multi-step sound trace witness -/

def afterCoinDeposit : BranchLedger :=
  { BranchLedger.genesis with totalIn := 1000, unassignedCoins := [1000] }

def afterDataDeposit : BranchLedger :=
  { afterCoinDeposit with
    totalIn := 1000 + Pins.dataReserve
    unassignedDataCount := 1 }

def afterPartialSpend : BranchLedger :=
  { afterDataDeposit with
    totalOut := 350
    unassignedCoins := [650] }

def afterDataRevoke : BranchLedger :=
  { afterPartialSpend with
    totalOut := 350 + Pins.dataReserve
    unassignedDataCount := 0 }

theorem b3_four_step_trace :
    SharedHiddenBalance afterDataRevoke := by
  have t : SoundTrace 4 BranchLedger.genesis afterDataRevoke :=
    .cons (.coinDeposit BranchLedger.genesis 1000)
      (.cons (.dataDeposit afterCoinDeposit)
        (.cons (.ordinaryCoinSpend afterDataDeposit [] [] 1000 300 650 50 rfl rfl)
          (.cons (.dataConsume afterPartialSpend (by decide))
            (.nil afterDataRevoke))))
  exact b3_shared_hidden_balance_trace b3_genesis_balanced t

end Ghost.Security.Examples

#print axioms Ghost.Security.Examples.nonce_collision_zero
#print axioms Ghost.Security.Examples.nonce_collision_one
#print axioms Ghost.Security.Examples.nonce_collision_two
#print axioms Ghost.Security.Examples.nonce_collision_1000_bound
#print axioms Ghost.Security.Examples.s1_sample_bound
#print axioms Ghost.Security.Examples.s4_sample_bound_q16
#print axioms Ghost.Security.Examples.b3_sample_bound_1000
#print axioms Ghost.Security.Examples.r3_sample_bound
#print axioms Ghost.Security.Examples.guard_release_exact_floor
#print axioms Ghost.Security.Examples.guard_cancel_exact_recommit
#print axioms Ghost.Security.Examples.r4_mldsa_after_sunset
#print axioms Ghost.Security.Examples.r4_hybrid_before_sunset
#print axioms Ghost.Security.Examples.r4_hybrid_blocked_at_sunset
#print axioms Ghost.Security.Examples.b3_four_step_trace

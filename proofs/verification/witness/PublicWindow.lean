import Std
import WebPolicy

namespace Ghost.Witness

structure Window where
  start : Nat
  tip : Nat
  clock : Nat
  difficulty : Nat
  saved : Nat
  total : Nat
  deriving DecidableEq

def signedPeriods (x : Window) : Int :=
  ((x.clock : Int) - x.start - drift).tdiv blockTime

def extra (x : Window) : Int := (x.total : Int) - x.saved

def checkStart (x : Window) :=
  decide (- (drift : Int) ≤ (x.clock : Int) - x.start ∧
          (x.clock : Int) - x.start ≤ blockTime * window)

def checkTime (x : Window) :=
  checkStart x &&
  decide ((x.clock : Int) - x.tip ≤ maxAge ∧ x.tip ≤ x.clock + drift)

def checkTipWork (x : Window) :=
  checkTime x && decide (0 < extra x ∧ signedPeriods x * x.difficulty ≤ multiplier * extra x)

def periods (x : Window) := (x.clock - x.start - drift) / blockTime
def due (x : Window) := periods x * x.difficulty
def minimum (x : Window) := max 1 ((due x + 3) / 4)

def Timely (x : Window) :=
  x.start ≤ x.clock + 30 ∧ x.clock ≤ x.start + 30720 ∧
  x.clock ≤ x.tip + 600 ∧ x.tip ≤ x.clock + 30

theorem constants :
    chainId = 6777972 ∧ blockTime = 30 ∧ window = 1024 ∧ drift = 30 ∧ maxAge = 600 ∧
    multiplier = 4 ∧ lead = 2 ∧ attemptsAfterFirst = 2 ∧ origins = 2 ∧ sources = 2 ∧
    display = 1 ∧ depth = 2 ∧ epoch = 8192 ∧ lag = 256 := by decide +kernel

theorem exactTime (x : Window) : checkTime x = true ↔ Timely x := by
  simp only [checkTime,checkStart,Bool.and_eq_true,decide_eq_true_eq,Timely,drift,
    maxAge,blockTime,window]
  omega

theorem pastClock (x : Window) (past : x.start+drift ≤ x.clock) :
    signedPeriods x = (periods x : Int) := by
  rw [signedPeriods,periods,Int.ofNat_tdiv,Int.natCast_sub (by omega),
    Int.natCast_sub (by omega)]

theorem nearClock (x : Window) (early : x.clock < x.start+drift) :
    signedPeriods x ≤ 0 ∧ periods x = 0 := by
  have neg : (x.clock : Int) - x.start - drift = - ((x.start : Int) + drift - x.clock) := by omega
  rw [signedPeriods,neg,Int.neg_tdiv,periods,Nat.sub_eq_zero_of_le (by omega :
    x.clock - x.start ≤ drift),Nat.zero_div]
  have pos := Int.tdiv_nonneg (a := (x.start : Int) + drift - x.clock)
    (b := blockTime) (by omega) (by omega)
  omega

end Ghost.Witness

#print axioms Ghost.Witness.constants
#print axioms Ghost.Witness.exactTime
#print axioms Ghost.Witness.pastClock
#print axioms Ghost.Witness.nearClock

import SampleValues
import Accounting

/- Map the public bytes of each accepted synthetic packet back to its
   evaluated statement. The finite table below is for reachability
   only. No universal result specializes the hash to that table. -/
namespace Ghost.Opening
namespace Samples

set_option maxHeartbeats 4000000

def payments (i : Fin 5) : Sample :=
  match i.val with
  | 0 => claimCase
  | 1 => partCase
  | 2 => fullCase
  | 3 => claimChange
  | _ => partChange

def disposition (release : Bool) := if release then releaseCase else revokeCase

def pay (i : Fin 5) : Use := (payments i).event .coin
def act (b : Bool) : Use := (disposition b).event (if b then .release else .revoke)

theorem coinFields : ∀ i, (payments i).Public coin coinRoute := by
  unfold Sample.Public
  decide +kernel

theorem dataFields : ∀ b, (disposition b).Public data dataRoute := by
  unfold Sample.Public
  decide +kernel

theorem checkedPayments {K : Hash} (i : Fin 5) (h : (payments i).Matches K) :
    Verified K (pay i) := by
  change CoinVerified K ((payments i).packet coin) ((payments i).trace)
  refine ⟨?_, ?_, ?_⟩
  · clear h
    revert i
    unfold Header
    decide +kernel
  · apply Sample.constrains _ _ _ h (coinFields i) <;> clear h <;> revert i <;> decide +kernel
  · clear h
    constructor
    · exact (payments i).publishedBytes coin coinRoute (coinFields i)
    · exact fun r _ c _ => (payments i).canonical r c
    · constructor
      · suffices g : ∀ l : Fin 32, ∀ k : Fin 8,
            bit ((payments i).trace 120 (3105 + 8*l.val + k.val)) from
          fun l hl k hk => g ⟨l,hl⟩ ⟨k,hk⟩
        revert i
        unfold bit
        decide +kernel
      · apply Sample.finite
        revert i
        decide +kernel
      · apply Sample.finite
        revert i
        decide +kernel
    · constructor
      · suffices g : ∀ l : Fin 32, ∀ k : Fin 8,
            bit ((payments i).trace 984 (3105 + 8*l.val + k.val)) from
          fun l hl k hk => g ⟨l,hl⟩ ⟨k,hk⟩
        revert i
        unfold bit
        decide +kernel
      · apply Sample.finite
        revert i
        decide +kernel
      · apply Sample.finite
        revert i
        decide +kernel
    · exact fun r _ c lo _ => (payments i).stable r c (by unfold carryBase; omega)
    · apply Sample.finite
      revert i
      decide +kernel
    · apply Sample.finite
      revert i
      decide +kernel
    · apply Sample.finite
      revert i
      unfold bit
      decide +kernel
    · apply Sample.finite
      revert i
      decide +kernel
    · constructor <;> revert i <;> decide +kernel

theorem checkedData {K : Hash} (b : Bool) (h : (disposition b).Matches K) :
    Verified K (act b) := by
  have dig : PublishedMarker K data ((disposition b).trace)
      (((disposition b).packet data).publicAt dataRoute) 79 := by
    apply Sample.constrains _ _ _ h (dataFields b) <;> clear h <;> revert b <;> decide +kernel
  cases b
  · change DataVerified K (revokeCase.packet data) (revokeCase.trace) nodeRevoke
    refine ⟨?_, ?_, ?_, ?_, dig⟩ <;> try unfold Header
    all_goals decide +kernel
  · change DataVerified K (releaseCase.packet data) (releaseCase.trace) nodeRelease
    refine ⟨?_, ?_, ?_, ?_, dig⟩ <;> try unfold Header
    all_goals decide +kernel

end Samples

end Ghost.Opening
#print axioms Ghost.Opening.Samples.coinFields
#print axioms Ghost.Opening.Samples.dataFields
#print axioms Ghost.Opening.Samples.checkedPayments
#print axioms Ghost.Opening.Samples.checkedData

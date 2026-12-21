import RuleAuthority
import Sample

namespace Ghost.Rule

open Ghost.Opening

structure Example where
  blocks : Nat
  digests : Nat
  carries : Nat
  inv : Nat
  frame : Nat
  authFrame : Nat

def Example.sample (x : Example) : Sample :=
  ⟨0,0,0,0,x.blocks,x.digests,0,x.carries,0,0⟩

def Example.tr (x : Example) : Trace := fun r c =>
  if c = inverse then x.inv else x.sample.trace r c

def octets (packed n : Nat) := List.ofFn fun i : Fin n => (Sample.byteAt packed i).val

def Example.result (x : Example) (over : Bool) : Digest :=
  Sample.packed (x.digests >>> (if over then 512 else 256))

def Example.table (x : Example) : Hash := fun m =>
  if m = octets x.frame 215 then x.result false
  else if m = octets x.authFrame 57 then x.result true
  else fun _ => 0

theorem sampleBounds (x : Example) (inv : x.inv < modulus) (r c : Nat) :
    x.tr r c < modulus := by
  unfold Example.tr
  split
  · exact inv
  · exact x.sample.canonical r c

theorem sampleBits (x : Example) {r c} (low : blockBase ≤ c)
    (upper : c < blockBase + 8*blockBytes) : bit (x.tr r c) := by
  change 2633 ≤ c at low
  change c < 3721 at upper
  have small : x.tr r c < 2 := by
    simp only [Example.tr, Sample.trace, carryBase, inverse, directionColumn, blockBase]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos low]
    exact Nat.mod_lt _ (by decide)
  have either : x.tr r c = 0 ∨ x.tr r c = 1 := by omega
  unfold bit
  rcases either with hz | ho
  · rw [hz]; decide
  · rw [ho]; decide

theorem sampleStable (x : Example) {r c} (hc : useBit ≤ c) : x.tr (r+1) c = x.tr r c := by
  have upper : carryBase ≤ c := Nat.le_trans (by decide) hc
  simp only [Example.tr,x.sample.stable r c upper]

-- The table is defined only on two messages whose digest bytes were
-- independently checked while extracting the synthetic Rust rows.
theorem twoReports (x : Example)
    (rule : policyFrame (ruleBody x.tr) = octets x.frame 215)
    (auth : overrideTag ++ List.ofFn (overrideInput x.tr) = octets x.authFrame 57)
    (ruleLimbs : ∀ j, digestAt x.tr ruleEnd j = pairLE (digestNat (x.result false)) j)
    (authLimbs : ∀ j, digestAt x.tr overrideEnd j = pairLE (digestNat (x.result true)) j) :
    Evaluated x.table x.tr := by
  have sep : octets x.authFrame 57 ≠ octets x.frame 215 := by
    intro eq
    have := congrArg List.length eq
    simp only [octets,List.length_ofFn] at this
    omega
  unfold policyFrame at rule
  constructor
  · unfold ruleDigest Example.table
    rw [rule, if_pos rfl]
    exact ruleLimbs
  · unfold authDigest Example.table
    rw [auth, if_neg sep, if_pos rfl]
    exact authLimbs

end Ghost.Rule

#print axioms Ghost.Rule.sampleBounds
#print axioms Ghost.Rule.sampleBits
#print axioms Ghost.Rule.sampleStable
#print axioms Ghost.Rule.twoReports

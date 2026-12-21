import RuleLayout
import Content

namespace Ghost.Rule

open Ghost.Opening

def switch (t : Trace) := t 0 useBit

def carried (t : Trace) (r base : Nat) : Word := fun i => t r (base+i)
def digestPart (d : Digest) : Bytes 32 := fun i => (d i).val
def ruleBody (t : Trace) : Bytes 192 := fun i =>
  readBlock t ruleStart (ruleTag.length+i.val)
def overrideInput (t : Trace) : Bytes 32 := fun i =>
  readBlock t overrideStart (overrideTag.length+i.val)

def ruleDigest (K : Hash) (t : Trace) :=
  K (ruleTag ++ List.ofFn (ruleBody t))

def authDigest (K : Hash) (t : Trace) :=
  K (overrideTag ++ List.ofFn (overrideInput t))

def designated (t : Trace) : Bytes 32 :=
  fun i => ruleBody t ⟨96+i.val, by omega⟩

def effective (t : Trace) : Bytes 32 :=
  fun i => fingerprint coin t ⟨146+i.val, by omega⟩

def slotRow (i : Fin 32) := firstRow ruleStart (ruleTag.length + (96+i.val))
def gateRow (i : Fin 32) :=
  firstRow coin.fingerprintRow (coin.fingerprintStart + (146+i.val))

def sumBytes (t : Trace) (n : Nat) : Nat :=
  (List.range n).foldl (fun a i => a + t 0 (overrideBase+i)) 0

-- Bit and column equations projected from the two ordinary evaluators.
-- The two gated zero equations are written as equalities modulo the field.
structure Gates (t : Trace) : Prop where
  canonical : ∀ r < 2048, ∀ c < 3890, t r c < modulus
  bits : ∀ r < 2048, ∀ c, blockBase ≤ c → c < blockBase + 8*blockBytes → bit (t r c)
  stable : ∀ r < 2047, ∀ c, useBit ≤ c → c < 3890 → t (r+1) c = t r c
  boolean : bit (switch t)
  guarded : (switch t * (sumBytes t 32 * t 0 inverse)) % modulus = switch t % modulus
  selected : ∀ i, effective t i =
    t (gateRow i) useBit * t (gateRow i) (ruleBase+i.val) % modulus
  named : ∀ i, designated t i = t (slotRow i) (overrideBase+i.val) % modulus
  direct : ∀ j, digestAt t ruleEnd j = pairLE (carried t ruleEnd ruleBase) j % modulus
  tied : ∀ j, (t overrideEnd useBit * digestAt t overrideEnd j) % modulus =
    (t overrideEnd useBit * pairLE (carried t overrideEnd overrideBase) j) % modulus

-- The digest function remains abstract. Its two calls refer to actual
-- row bytes and the last permutation rows checked in the projection.
structure Evaluated (K : Hash) (t : Trace) : Prop where
  rule : Reports t ruleEnd (ruleDigest K t)
  auth : Reports t overrideEnd (authDigest K t)

theorem layout : ruleStart = 0 ∧ ruleEnd = 47 ∧ overrideStart = 48 ∧ overrideEnd = 71 ∧
    ruleTag.length = 23 ∧ overrideTag.length = 25 ∧ ruleTag ≠ overrideTag ∧
    coin.fingerprintRow = 72 ∧ coin.fingerprintStart = 26 ∧
    blockBase = 2633 ∧ blockBytes = 136 ∧ rounds = 24 ∧ useBit = 3824 ∧
    ruleBase = 3825 ∧ overrideBase = 3857 ∧ inverse = 3889 := by
  decide +kernel

theorem visibleRows (i : Fin 32) : slotRow i < 2048 ∧ gateRow i < 2048 := by
  change firstRow 0 (23+(96+i.val)) < 2048 ∧ firstRow 72 (26+(146+i.val)) < 2048
  unfold firstRow blockBytes rounds
  omega

end Ghost.Rule

#print axioms Ghost.Rule.layout
#print axioms Ghost.Rule.visibleRows

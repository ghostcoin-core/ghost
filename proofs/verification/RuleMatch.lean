import RuleRange

namespace Ghost.Rule

open Ghost.Opening

variable {K : Hash} {t : Trace}

theorem digestByte (d : Digest) (i : Fin 32) : digestNat d i.val = digestPart d i := by
  simp [digestNat,digestPart]

theorem enabledRule (g : Gates t) (e : Evaluated K t) (on : switch t = 1) :
    effective t = digestPart (ruleDigest K t) := by
  have ties : ∀ j, pairLE (carried t ruleEnd ruleBase) j % modulus =
      pairLE (digestNat (ruleDigest K t)) j := fun j => (g.direct j).symm.trans (e.rule j)
  have h := unpack (chosenBytes g on ruleEnd (by decide)) (digestBound _) ties
  funext i
  have b := h _ i.isLt
  unfold carried at b
  rw [ruleBytes g (by decide) i.isLt] at b
  rw [rulePresent g on,b,digestByte]

theorem enabledAuth (g : Gates t) (e : Evaluated K t) (on : switch t = 1) :
    designated t = digestPart (authDigest K t) := by
  have ties : ∀ j, pairLE (carried t overrideEnd overrideBase) j % modulus =
      pairLE (digestNat (authDigest K t)) j := by
    intro j
    have tie := g.tied j
    rw [carriedBit g (by decide),on,Nat.one_mul,Nat.one_mul] at tie
    unfold digestAt at tie
    rw [Nat.mod_mod] at tie
    exact tie.symm.trans (e.auth j)
  have h := unpack (namedBytes g overrideEnd (by decide)) (digestBound _) ties
  funext i
  have b := h _ i.isLt
  unfold carried at b
  rw [overrideBytes g (by decide) i.isLt] at b
  rw [overridePresent g,b,digestByte]

theorem running (t : Trace) (n : Nat) :
    sumBytes t (n+1) = sumBytes t n + t 0 (overrideBase+n) := by
  simp [sumBytes,List.range_succ]

theorem requiredSum (g : Gates t) (on : switch t = 1) : 0 < sumBytes t 32 := by
  have eq := g.guarded
  rw [on, Nat.one_mul] at eq
  by_cases z : sumBytes t 32 = 0
  · rw [z,Nat.zero_mul] at eq
    exact absurd eq (by decide)
  · omega

theorem requiredByte (g : Gates t) (on : switch t = 1) :
    ∃ i, designated t i ≠ 0 := by
  have h := requiredSum g on
  apply Classical.byContradiction
  intro none
  have all : ∀ n ≤ 32, sumBytes t n = 0 := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have clean : designated t ⟨n,hn⟩ = 0 := Classical.byContradiction fun bad => none ⟨_,bad⟩
      rw [overridePresent g] at clean
      rw [running,ih (by omega),Nat.zero_add]
      exact clean
  have := all 32 (by decide)
  omega

end Ghost.Rule

#print axioms Ghost.Rule.digestByte
#print axioms Ghost.Rule.enabledRule
#print axioms Ghost.Rule.enabledAuth
#print axioms Ghost.Rule.running
#print axioms Ghost.Rule.requiredSum
#print axioms Ghost.Rule.requiredByte

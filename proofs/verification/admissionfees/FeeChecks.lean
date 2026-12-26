import FeeHeaders

namespace Ghost.AdmissionFees
open Quote RevealEncoding

variable {p : Profile} {k : Kind} {paid n : Nat}

theorem notSeen (a : Option α) : a.isNone = !a.isSome := by cases a <;> rfl

theorem prepareIff (p : Profile) : prepare p = none ↔ Ready p := by
  unfold prepare Ready safeHeader
  dsimp only
  simp only [(arithmetic p.parent).1,(arithmetic p.parent).2.1,(arithmetic p.parent).2.2.2,
    show first p = start p.height from rfl,notSeen]
  grind

theorem legalIff (k : Kind) (n : Nat) : allowed k n = true ↔ legal k n := by
  simp only [allowed,decide_eq_true_eq,legal,(bounds k).2]

theorem coveredIff (k : Kind) (v beta n : Nat) :
    covered k v beta = .fee n ↔ legal k v ∧ beta ≤ v / units k ∧ v = n := by
  rw [← legalIff]
  simp [covered,(bounds k).1]
  grind

theorem priorIff (k : Kind) (p : Profile) (paid n : Nat) :
    prior k p paid = .fee n ↔
      start p.height / 4 ≠ 0 ∧ (p.fields (previous p.height)).isSome = true ∧
      p.previous k < 2^128 ∧ paid = p.previous k ∧ legal k paid ∧
      p.beta ≤ paid / units k ∧ paid = n := by
  unfold prior
  dsimp only
  simp only [priorValue,(priorIndex p).1,show first p = start p.height from rfl,
    width,notSeen,show childOf p.parent = p.beta from rfl]
  split
  · simp; omega
  split
  · simp_all
  split
  · grind
  split
  · simp_all
  rw [coveredIff]
  grind

theorem matchIff (k : Kind) (p : Profile) (paid : Nat) :
    matchesPrice p.refs p.height (units k) paid ↔
    paid = p.current k ∨ (start p.height / 4 ≠ 0 ∧ paid = p.previous k) := by
  simp only [matchesPrice,computed,Profile.current,Profile.previous]

theorem requestIff (k : Kind) (p : Profile) (paid n : Nat) :
    request k p paid = .fee n ↔ paid = n ∧ legal k paid ∧ Needed p k paid ∧
      accepted p.refs p.height (units k) paid p.beta := by
  unfold request
  dsimp only
  simp only [currentValue,accepted,matchIff,Needed,show childOf p.parent = p.beta from rfl]
  by_cases ok : allowed k paid = true
  · have valid := (legalIff ..).mp ok
    have max := (classBounds k).2.2
    have fits : paid < 2^128 := by unfold legal at valid; omega
    rw [if_neg (by simp [ok])]
    split
    · rw [priorIff]
      grind
    · rw [coveredIff]
      grind
  · have invalid := mt (legalIff k paid).mpr ok
    simp [ok,invalid]

theorem requested (k : Kind) (p : Profile) (paid n : Nat) :
    quote k p (some paid) = .fee n ↔ paid = n ∧ Live p k paid := by
  rw [Live,← prepareIff,exactNative]
  unfold quote
  cases gate : prepare p with
  | some e => simp
  | none =>
    dsimp only
    rw [currentValue]
    split
    · simp
      unfold Profile.current at *
      omega
    · rw [requestIff]
      change _ ↔ paid = n ∧ _ ∧ _ ∧ p.current k < 2^128 ∧ _
      grind

theorem fresh (k : Kind) (p : Profile) (n : Nat) :
    quote k p none = .fee n ↔ p.current k = n ∧ Live p k n := by
  rw [Live,← prepareIff,exactNative]
  unfold quote
  cases gate : prepare p with
  | some e => simp
  | none =>
    dsimp only
    rw [currentValue]
    split
    · simp
      unfold Profile.current at *
      omega
    · rw [coveredIff]
      simp only [Needed,accepted,matchIff]
      change legal k (p.current k) ∧ p.beta ≤ p.current k / units k ∧ _ ↔
        _ ∧ _ ∧ _ ∧ p.current k < 2^128 ∧ _
      grind

theorem sameFee {paid offered : Nat} (ok : quote k p (some paid) = .fee offered) :
    offered = paid := ((requested ..).mp ok).1.symm

theorem currentOffer (k : Kind) (p : Profile) (n : Nat) :
    quote k p none = .fee n ↔
      p.current k = n ∧ quote k p (some n) = .fee n := by
  rw [fresh,requested,and_iff_right rfl]

theorem liveNode (small : p.refs (start p.height) < 2^96) :
    Live p k paid ↔ Ready p ∧ Needed p k paid ∧ legal k paid ∧
      nodeAccepts p.refs p.height (units k) paid p.beta := by
  rw [Live,nativeNode _ small]

theorem maximumWord (live : Live p k paid) :
    0 < paid ∧ paid ≤ limit k ∧ paid < 2^96 ∧ units k * p.beta ≤ paid := by
  obtain ⟨_,ok,cover,_⟩ := (exactNative ..).mp live.2.2
  exact ⟨ok.1,ok.2,Nat.lt_of_le_of_lt ok.2 (classBounds k).2.2,
    (inclusionCover (classBounds k).1).mp cover⟩

-- The native 128-bit total check suffices to invoke node agreement,
-- even without a separate 96-bit assumption on the current reference.
theorem nodeIff (p : Profile) (k : Kind) (paid : Nat) :
    Live p k paid ↔ Ready p ∧ Needed p k paid ∧ p.current k < 2^128 ∧ legal k paid ∧
      nodeAccepts p.refs p.height (units k) paid p.beta := by
  rw [Live,exactNative]
  have gas := (classBounds k).1
  constructor
  · rintro ⟨ready,needed,price,bounded,accepted⟩
    have small := (classBounds k).2.2
    have current : Bundle.charge (p.refs (Bundle.windowStart p.height)) (units k) < Bundle.modulus := by
      rw [← Quote.first]
      unfold Bundle.modulus
      omega
    have fits : paid < Bundle.modulus := by unfold legal at bounded; unfold Bundle.modulus; omega
    exact ⟨ready,needed,price,bounded,nodeOfAccepted gas current fits accepted⟩
  · rintro ⟨ready,needed,price,bounded,chosen⟩
    exact ⟨ready,needed,price,bounded,acceptedOfNode gas chosen⟩

theorem priceOfPacket (live : Live p k paid) :
    nodeAccepts p.refs p.height (units k) paid p.beta :=
  ((nodeIff ..).mp live).2.2.2.2

-- The selected reference is either the next child or a readable
-- header. In particular no zero default for a missing field can justify
-- a packet, even when a zero base fee would have the matching price.
def Accounted (p : Profile) (k : Kind) (paid : Nat) :=
  ∃ u, (u = p.height ∨ (p.fields u).isSome = true) ∧
    u ≤ p.height ∧ p.height - u ≤ 7 ∧ u % 4 = 0 ∧
    Bundle.choose p.refs p.height (units k) paid u ∧
    (∀ v, Bundle.choose p.refs p.height (units k) paid v → v = u) ∧
    Bundle.charge (p.refs u) (units k) = paid ∧
    paid = Bundle.burn (p.refs u) (units k) p.beta + Bundle.tip (p.refs u) (units k) p.beta ∧
    units k * p.beta ≤ Bundle.burn (p.refs u) (units k) p.beta

theorem selectedPresent {u : Nat} (live : Live p k paid)
    (choice : Bundle.choose p.refs p.height (units k) paid u) :
    u = p.height ∨ (p.fields u).isSome = true := by
  unfold Bundle.choose at choice
  dsimp only at choice
  obtain ⟨_,rule⟩ := choice
  split at rule
  · rw [rule,← Quote.first]
    exact live.1.2.2.2
  · rename_i notCurrent
    rw [rule.2.2.2,← Quote.preceding]
    apply Or.inr
    apply live.2.1
    intro paidEq
    apply notCurrent
    rw [← Quote.first]
    exact paidEq.symm

theorem accounted (live : Live p k paid) : Accounted p k paid := by
  obtain ⟨u,choice,covers⟩ := priceOfPacket live
  obtain ⟨le,near,boundary⟩ := Bundle.noLongWalk choice
  obtain ⟨split,covered,_⟩ := Bundle.matchedSplit choice covers
  exact ⟨u,selectedPresent live choice,le,near,boundary,choice,
    fun _ other => Bundle.singleChoice other choice,(Bundle.exactMatch choice).2,split,covered⟩

#print axioms notSeen
#print axioms prepareIff
#print axioms legalIff
#print axioms coveredIff
#print axioms priorIff
#print axioms matchIff
#print axioms requestIff
#print axioms requested
#print axioms fresh
#print axioms sameFee
#print axioms currentOffer
#print axioms liveNode
#print axioms maximumWord
#print axioms nodeIff
#print axioms priceOfPacket
#print axioms selectedPresent
#print axioms accounted

end Ghost.AdmissionFees

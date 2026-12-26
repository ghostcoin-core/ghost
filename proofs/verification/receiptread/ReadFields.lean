import HeaderPrefix
import ExtractedRead

/- The receipt projector supplies the tag ranges and length guards
   required by the shared canonical RLP proof. Both readers split the
   next item before applying the list / string check. -/
namespace Ghost.ReceiptRead
open HeaderParse

def Field (kind : Bool) (raw value rest : Bytes) : Prop :=
  ∃ part : Part, Canonical part ∧ part.list = kind ∧ part.value = value ∧ raw = part.wire ++ rest

def readField (kind : Bool) (raw : Bytes) : Option (Bytes × Bytes) :=
  (readPart raw).bind fun (p,rest) => if p.list = kind then some (p.value, rest) else none

theorem readFieldIff {kind raw value rest} :
    readField kind raw = some (value, rest) ↔ Field kind raw value rest := by
  unfold readField Field
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨p, tail⟩,h,e⟩
    obtain ⟨good,eq⟩ := read_exact.mp h
    dsimp only at e
    split at e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨p,good,by assumption,rfl,eq⟩
    · contradiction
  · rintro ⟨p,good,rfl,rfl,eq⟩
    exact ⟨(p,rest),read_exact.mpr ⟨good,eq⟩,by simp⟩

theorem advances {k raw v rest} (h : Field k raw v rest) : rest.length < raw.length := by
  obtain ⟨p,h,_,_,rfl⟩ := h
  have := canonical_nonempty h
  rw [List.length_append]
  omega

theorem fieldLimit {k raw v rest} (h : Field k raw v rest) : v.length < 2^32 := by
  obtain ⟨p,h,_,rfl,_⟩ := h
  exact (canonical_size h).2

theorem deterministic {k raw v w tail other}
    (h : Field k raw v tail) (g : Field k raw w other) : v = w ∧ tail = other :=
  Prod.mk.inj (Option.some.inj ((readFieldIff.mpr h).symm.trans (readFieldIff.mpr g)))

def withField {α} (k : Bool) (raw : Bytes) (next : Bytes → Bytes → Option α) : Option α :=
  (readField k raw).bind fun (v,rest) => next v rest

def lastField {α} (k : Bool) (raw : Bytes) (next : Bytes → Option α) : Option α :=
  withField k raw fun v rest => if rest.isEmpty then next v else none

theorem withFieldIff {α} {k raw} {next : Bytes → Bytes → Option α} {x} :
    withField k raw next = some x ↔ ∃ v rest, Field k raw v rest ∧ next v rest = some x := by
  unfold withField
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨v,rest⟩,h,e⟩
    exact ⟨v,rest,readFieldIff.mp h,e⟩
  · rintro ⟨v,rest,h,e⟩
    exact ⟨(v,rest),readFieldIff.mpr h,e⟩

theorem lastFieldIff {α} {k raw} {next : Bytes → Option α} {x} :
    lastField k raw next = some x ↔ ∃ v, Field k raw v [] ∧ next v = some x := by
  rw [lastField,withFieldIff]
  constructor
  · rintro ⟨v,rest,h,e⟩
    cases rest with
    | nil => exact ⟨v,h,e⟩
    | cons => simp at e
  · rintro ⟨v,h,e⟩
    exact ⟨v,[],h,e⟩

def strip : Bytes → Option Bytes
  | [] => none
  | b :: rest =>
    if typed b.toNat then some rest
    else if legacy b.toNat then some (b :: rest) else none

def Envelope (raw enclosed : Bytes) :=
  (∃ b : UInt8, raw = b :: enclosed ∧ 1 ≤ b.toNat ∧ b.toNat ≤ 127) ∨
  (raw = enclosed ∧ ∃ b rest, raw = b :: rest ∧ 192 ≤ b.toNat)

theorem stripIff {raw enclosed} : strip raw = some enclosed ↔ Envelope raw enclosed := by
  cases raw with
  | nil => simp [strip,Envelope]
  | cons b tail =>
    have hb := b.toNat_lt
    simp [strip,Envelope,typed,legacy,and_assoc]
    by_cases a : b :: tail = enclosed <;> by_cases t : tail = enclosed <;>
      split <;> simp [a,t] <;> omega

def statusBytes (success : Bool) : Bytes := if success then [1] else []

theorem statusIff {bs s} : status bs = some s ↔ bs = statusBytes s := by
  cases bs with
  | nil => cases s <;> decide
  | cons b tail =>
    cases tail with
    | nil =>
      by_cases h : b = 1
      · subst b; cases s <;> decide
      · cases s <;> simp [status,statusBytes,h]
    | cons c cs => cases s <;> simp [status,statusBytes]

structure ReceiptHead where
  success : Bool
  gas : Bytes
  bloom : Bytes
  logs : Bytes
  deriving DecidableEq

def WellFormed (raw : Bytes) (h : ReceiptHead) : Prop :=
  ∃ outer body a b c,
    Envelope raw outer ∧ Field true outer body [] ∧ Field false body (statusBytes h.success) a ∧
    Field false a h.gas b ∧ Minimal h.gas ∧ h.gas.length ≤ 8 ∧
    Field false b h.bloom c ∧ h.bloom.length = 256 ∧ Field true c h.logs []

def readHead (raw : Bytes) : Option ReceiptHead :=
  (strip raw).bind fun outer =>
    lastField true outer fun body =>
      withField false body fun flag a =>
        (status flag).bind fun success =>
          withField false a fun gas b =>
            if !gasValid gas then none else
            withField false b fun bloom c =>
              if !bloomValid bloom then none else
              lastField true c fun logs => some ⟨success,gas,bloom,logs⟩

theorem gateIff {α} {b : Bool} {s : Option α} {x} :
    (if !b then none else s) = some x ↔ b = true ∧ s = some x := by cases b <;> simp

theorem headIff {raw h} : readHead raw = some h ↔ WellFormed raw h := by
  simp only [readHead,Option.bind_eq_some_iff,lastFieldIff,withFieldIff,gateIff,
    stripIff,statusIff,gasValid,bloomValid,decide_eq_true_eq,Option.some.injEq]
  constructor
  · rintro ⟨o,u,b,l,f,a,s,ok,rfl,g,t,p,⟨i,n⟩,bloom,c,w,sz,logs,ls,rfl⟩
    exact ⟨o,b,a,t,c,u,l,s,p,i,n,w,sz,ls⟩
  · obtain ⟨ok,g,bl,logs⟩ := h
    rintro ⟨o,b,a,t,c,u,l,s,p,i,n,w,sz,ls⟩
    exact ⟨o,u,b,l,_,a,s,ok,rfl,g,t,p,⟨i,n⟩,bl,c,w,sz,logs,ls,rfl⟩

theorem gasBound {raw h} (ok : readHead raw = some h) :
    Minimal h.gas ∧ integer h.gas < 2^64 ∧ (integer h.gas = 0 ↔ h.gas = []) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,m,b,_⟩ := headIff.mp ok
  exact ⟨m,link_fits b,minimal_zero m⟩

theorem sameGas {raw h other h'} (x : readHead raw = some h) (y : readHead other = some h')
    (eq : integer h.gas = integer h'.gas) : h.gas = h'.gas :=
  canonical_integer_unique (gasBound x).1 (gasBound y).1 eq

#print axioms readFieldIff
#print axioms advances
#print axioms fieldLimit
#print axioms deterministic
#print axioms withFieldIff
#print axioms lastFieldIff
#print axioms stripIff
#print axioms statusIff
#print axioms gateIff
#print axioms headIff
#print axioms gasBound
#print axioms sameGas

end Ghost.ReceiptRead

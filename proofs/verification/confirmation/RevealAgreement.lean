import TypedEffect

namespace Ghost.Confirmation

abbrev coinType : Nat := 80
abbrev dataType : Nat := 81
abbrev accountType : Nat := 82
abbrev coinSize : Nat := 1638987
abbrev dataSize : Nat := 1638747

-- These are the fields compared by the two reveal handlers. For data,
-- word is the purpose's last byte and zeroHigh covers its first 31 bytes.
structure Fields where
  version : Nat
  chain : Nat
  marker : Nat
  word : Nat
  zeroHigh : Bool
  party : Nat
  out : Nat
  note : Nat
  deriving DecidableEq

structure Tags where
  spendCoin : Nat
  decideData : Nat
  commitCoin : Nat
  commitData : Nat

structure Logs where
  read : ReadReceipt
  fields : Blob → Fields
  tags : Tags

def matchedRemainder (f : Fields) : Payload → Verdict Append
  | .remainder a recipient amount size =>
    pass (size == 472 && a.salt.isNone && a.leaf == f.word && a.note == f.note &&
          recipient == f.party && amount == f.out) .effect (.ok a)
  | _ => .failed .effect

-- For a decoded ordinary reveal the parser always sets salt to none.
theorem remainderIff (f : Fields) (data : Payload) (a : Append) :
    matchedRemainder f data = .ok a ↔ data = .remainder a f.party f.out 472 ∧
      a.salt = none ∧ a.leaf = f.word ∧ a.note = f.note := by
  cases data <;> simp [matchedRemainder,passIff]
  grind

def coinReveal (o : Logs) (p : Pair) : Verdict Append :=
  let f := o.fields p.tx
  pass (p.tx.size == coinSize && f.version == 2) .effect <|
  thenCheck (effect o.read p coinType .coin [o.tags.spendCoin,f.marker]) (matchedRemainder f)

def coinAgrees (o : Logs) (p : Pair) (a : Append) : Prop :=
  let f := o.fields p.tx
  p.tx.size = coinSize ∧ f.version = 2 ∧
    exactEffect o.read p coinType .coin [o.tags.spendCoin,f.marker] (.remainder a f.party f.out 472) ∧
    a.salt = none ∧ a.leaf = f.word ∧ a.note = f.note

theorem coinIff (o : Logs) (p : Pair) (a : Append) :
    coinReveal o p = .ok a ↔ coinAgrees o p a := by
  simp [coinReveal,coinAgrees,passIff,thenIff,effectIff,remainderIff,and_assoc]
  intro _ _
  constructor
  · rintro ⟨_,accepted,rfl,rest⟩
    exact ⟨accepted,rest⟩
  · rintro ⟨accepted,rest⟩
    exact ⟨_,accepted,rfl,rest⟩

def dataFields (f : Fields) (data : Payload) : Bool :=
  f.zeroHigh && (f.word == 1 || f.word == 2) && f.out == 0 &&
    decide (data = .decision f.word f.party)

def dataReveal (o : Logs) (p : Pair) : Verdict Unit :=
  let f := o.fields p.tx
  pass (p.tx.size == dataSize && f.version == 1) .effect <|
  thenCheck (effect o.read p dataType .data [o.tags.decideData,f.marker]) fun d =>
  pass (dataFields f d) .effect (.ok ())

def dataAgrees (o : Logs) (p : Pair) : Prop :=
  let f := o.fields p.tx
  p.tx.size = dataSize ∧ f.version = 1 ∧
    exactEffect o.read p dataType .data [o.tags.decideData,f.marker] (.decision f.word f.party) ∧
    f.zeroHigh = true ∧ (f.word = 1 ∨ f.word = 2) ∧ f.out = 0

theorem dataIff (o : Logs) (p : Pair) :
    dataReveal o p = .ok () ↔ dataAgrees o p := by
  simp [dataReveal,dataFields,dataAgrees,passIff,thenIff,effectIff,and_assoc]
  intro _ _
  constructor
  · rintro ⟨_,accepted,high,purpose,out,rfl⟩
    exact ⟨accepted,high,purpose,out⟩
  · rintro ⟨accepted,high,purpose,out⟩
    exact ⟨_,accepted,high,purpose,out,rfl⟩

theorem coinFields {o : Logs} {p : Pair} {a : Append} (ok : coinReveal o p = .ok a) :
    let f := o.fields p.tx
    o.read p.index p.receipt =
      some ⟨true,[⟨.coin,[o.tags.spendCoin,f.marker],.remainder a f.party f.out 472⟩]⟩ ∧
      a.leaf = f.word ∧ a.note = f.note := by
  have accepted := (coinIff ..).mp ok
  exact ⟨accepted.2.2.1.2.2.2,accepted.2.2.2.2⟩

theorem dataFieldsExact {o : Logs} {p : Pair} (ok : dataReveal o p = .ok ()) :
    let f := o.fields p.tx
    (f.word = 1 ∨ f.word = 2) ∧ f.zeroHigh = true ∧ f.out = 0 ∧
      o.read p.index p.receipt =
        some ⟨true,[⟨.data,[o.tags.decideData,f.marker],.decision f.word f.party⟩]⟩ := by
  obtain ⟨_,_,log,high,kind,out⟩ := (dataIff ..).mp ok
  exact ⟨kind,high,out,log.2.2.2⟩

def checkReveal (o : Logs) (p : Pair) : Verdict Unit :=
  if p.tx.kind = coinType then thenCheck (coinReveal o p) (fun _ => .ok ())
  else if p.tx.kind = dataType then dataReveal o p
  else .failed .effect

theorem revealIff (o : Logs) (p : Pair) :
    checkReveal o p = .ok () ↔ (∃ a, coinAgrees o p a) ∨ dataAgrees o p := by
  have kind (a) (ok : coinAgrees o p a) : p.tx.kind = coinType := ok.2.2.1.1
  have other (ok : dataAgrees o p) : p.tx.kind = dataType := ok.2.2.1.1
  by_cases coin : p.tx.kind = coinType
  · have no : ¬ dataAgrees o p := fun yes => (by decide : coinType ≠ dataType) (coin.symm.trans (other yes))
    simp [checkReveal,coin,thenIff,coinIff,no]
  · have no (a) : ¬coinAgrees o p a := fun yes => coin (kind a yes)
    by_cases data : p.tx.kind = dataType
    · simp [checkReveal,data,no,dataIff]
    · have absent : ¬dataAgrees o p := fun yes => data (other yes)
      simp [checkReveal,coin,data,no,absent]

end Ghost.Confirmation

#print axioms Ghost.Confirmation.remainderIff
#print axioms Ghost.Confirmation.coinIff
#print axioms Ghost.Confirmation.dataIff
#print axioms Ghost.Confirmation.coinFields
#print axioms Ghost.Confirmation.dataFieldsExact
#print axioms Ghost.Confirmation.revealIff

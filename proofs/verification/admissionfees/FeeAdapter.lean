import FeeWindows

namespace Ghost.AdmissionFees
open RevealEncoding Quote

def kind : Class → Kind
  | .coin => .coin
  | .data => .data

-- Both submission APIs receive a u128. A successful native request can
-- return only this value, so its input bytes are also its output bytes.
def check (p : Profile) (cls : Class) (word : Bytes) : Except QuoteFault Amount :=
  if size : word.length = 16 then
    match quote (kind cls) p (some (HeaderParse.integer word)) with
    | .failed why => .error why
    | .fee _ => .ok ⟨word,size⟩
  else .error .amount

def atPrice (p : Profile) (c : Chain) : Chain :=
  { c with height := p.tip,quote := check p }

theorem amountWord {a b : Amount} :
    HeaderParse.integer a.val = HeaderParse.integer b.val ↔ a = b := by
  constructor
  · intro eq
    exact Subtype.ext (HeaderParse.integer_injective (a.property.trans b.property.symm) eq)
  · rintro rfl; rfl

theorem exactlyChecked {p : Profile} {cls : Class} {word n}
    (size : word.length = 16) (ok : quote (kind cls) p (some (HeaderParse.integer word)) = .fee n) :
    check p cls word = .ok ⟨word,size⟩ ∧ HeaderParse.integer word = n := by
  simp only [check,dif_pos size,ok,true_and]
  exact (sameFee ok).symm

theorem checkIff {p : Profile} {cls : Class} {word : Bytes}
    (size : word.length = 16) (returned : Amount) :
    check p cls word = .ok returned ↔
      returned.val = word ∧ Live p (kind cls) (HeaderParse.integer word) := by
  unfold check
  rw [dif_pos size]
  cases answer : quote (kind cls) p (some (HeaderParse.integer word)) with
  | failed q =>
    have no : ¬Live p (kind cls) (HeaderParse.integer word) := by
      intro valid
      have hit := (requested ..).mpr ⟨rfl,valid⟩
      rw [answer] at hit
      contradiction
    simp [no]
  | fee n =>
    have live := ((requested ..).mp answer).2
    simp only [Except.ok.injEq,live,and_true]
    exact ⟨fun eq => (congrArg Subtype.val eq).symm,fun eq => Subtype.ext eq.symm⟩

theorem numericCheck (p : Profile) (cls : Class) (word : Bytes) (size : word.length = 16) :
    (∃ result, check p cls word = .ok result) ↔ Live p (kind cls) (HeaderParse.integer word) := by
  constructor
  · rintro ⟨result,ok⟩
    exact ((checkIff size result).mp ok).2
  · intro accepted
    exact ⟨⟨word,size⟩,(checkIff size _).mpr ⟨rfl,accepted⟩⟩

theorem toPrice (k : Kind) (p : Profile) (n : Nat) :
    (quote k p none).result = .ok n ↔ p.current k = n ∧ Live p k n := by
  rw [← fresh]
  cases quote k p none <;> simp [Outcome.result]

theorem quoteError (p : Profile) (cls : Class) (fee : Amount) (e : QuoteFault) :
    check p cls fee.val = .error e ↔
      quote (kind cls) p (some (HeaderParse.integer fee.val)) = .failed e := by
  unfold check
  rw [dif_pos fee.property]
  cases quote (kind cls) p (some (HeaderParse.integer fee.val)) <;> simp

#print axioms amountWord
#print axioms exactlyChecked
#print axioms checkIff
#print axioms numericCheck
#print axioms toPrice
#print axioms quoteError

end Ghost.AdmissionFees

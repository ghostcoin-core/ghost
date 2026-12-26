import FeeAdapter

namespace Ghost.AdmissionFees

structure Answers where
  offer : Outcome
  paid : Nat
  checked : Outcome

structure Row where
  tail : Tail
  fields : List (Option Quote.Parent)
  coin : Answers
  data : Answers

-- Replay the fee arithmetic on exactly the tuples observed by Rust.
def compact (r : Row) : Profile :=
  let start := r.tail.count - r.fields.length
  ⟨r.tail.tip,fun h => if h < start then none else r.fields[h-start]?.join⟩

def answers (p : Profile) (k : Quote.Kind) (a : Answers) : Bool :=
  decide (quote k p none = a.offer ∧ quote k p (some a.paid) = a.checked)

def agrees (p : Profile) (r : Row) := answers p .coin r.coin && answers p .data r.data

def reused (a b : Row) : Bool :=
  decide (a.coin.offer = .fee b.coin.paid ∧ a.data.offer = .fee b.data.paid)

def inputs (t : Tail) := t.headers.map fun raw =>
  (HeaderParse.feeFields raw).map fun (limit,used,base) => Quote.Parent.mk limit used base

def rawAgrees (r : Row) := decide (inputs r.tail = r.fields) && agrees (profile r.tail) r

theorem compactExact {r : Row} (reads : inputs r.tail = r.fields) :
    compact r = profile r.tail := by
  simp only [compact,profile,← reads,inputs,List.length_map]
  congr 1
  funext h
  simp only [headerAt,List.getElem?_map]
  split
  · rfl
  · cases r.tail.headers[h - (r.tail.count - r.tail.headers.length)]? <;> rfl

theorem recorded {r : Row} (reads : inputs r.tail = r.fields) :
    rawAgrees r = agrees (compact r) r := by simp [rawAgrees,reads,compactExact reads]

#print axioms compactExact
#print axioms recorded

end Ghost.AdmissionFees

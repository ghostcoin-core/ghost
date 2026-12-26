import PositionList

namespace Ghost.Confirmation

inductive Issue where
  | network | block | body | transactions | receipts | transaction | funding | receipt | effect
  deriving DecidableEq

inductive Verdict (α : Type) where
  | failed (issue : Issue)
  | ok (value : α)
  deriving DecidableEq

def pass (ok : Bool) (error : Issue) (rest : Verdict α) :=
  if ok then rest else .failed error

def need (item : Option α) (error : Issue) (check : α → Verdict β) : Verdict β :=
  match item with
  | none => .failed error
  | some x => check x

def thenCheck (item : Verdict α) (check : α → Verdict β) : Verdict β :=
  match item with
  | .failed e => .failed e
  | .ok x => check x

theorem passIff (ok : Bool) (e : Issue) (rest : Verdict α) (out : α) :
    pass ok e rest = .ok out ↔ ok = true ∧ rest = .ok out := by
  cases ok <;> simp [pass]

theorem needIff (item : Option α) (e : Issue) (check : α → Verdict β) (out : β) :
    need item e check = .ok out ↔ ∃ x, item = some x ∧ check x = .ok out := by
  cases item <;> simp [need]

theorem thenIff (v : Verdict α) (check : α → Verdict β) (out : β) :
    thenCheck v check = .ok out ↔ ∃ x, v = .ok x ∧ check x = .ok out := by
  cases v <;> simp [thenCheck]

structure Body where
  txs : List Blob
  receipts : List Blob
  deriving DecidableEq

structure Header where
  roots : Option (Nat × Nat)
  deriving DecidableEq

structure Pair where
  index : Nat
  tx : Blob
  receipt : Blob
  deriving DecidableEq

structure Codec where
  digest : Blob → Nat
  root : List Blob → Nat

def pairAt (body : Body) (index : Nat) : Verdict Pair :=
  need body.txs[index]? .transaction fun tx =>
  need body.receipts[index]? .transaction fun receipt => .ok ⟨index,tx,receipt⟩

def onlyIndex : List Nat → Option Nat
  | [i] => some i
  | _ => none

def checkPair (o : Codec) (header : Header) (sent : Nat) (body : Body) : Verdict Pair :=
  pass (shape body.txs.length body.receipts.length) .body <|
  need header.roots .block fun roots =>
  pass (fits maxListBytes body.txs) .body <|
  pass (fits maxListBytes body.receipts) .body <|
  pass (o.root body.txs == roots.1) .transactions <|
  pass (o.root body.receipts == roots.2) .receipts <|
  need (onlyIndex (positions o.digest sent body.txs)) .transaction (pairAt body)

def certified (o : Codec) (header : Header) (sent : Nat) (b : Body) (p : Pair) : Prop :=
  b.txs.length = b.receipts.length ∧ 1 ≤ b.txs.length ∧ b.txs.length ≤ maxItems ∧
  legal b.txs ∧ legal b.receipts ∧ header.roots = some (o.root b.txs,o.root b.receipts) ∧
  sole o.digest sent b.txs p.index ∧ b.txs[p.index]? = some p.tx ∧ b.receipts[p.index]? = some p.receipt

theorem onlyIff (js : List Nat) (i : Nat) : onlyIndex js = some i ↔ js = [i] := by
  cases js with
  | nil => simp [onlyIndex]
  | cons j tail => cases tail <;> simp [onlyIndex]

theorem atIff (b : Body) (i : Nat) (p : Pair) :
    pairAt b i = .ok p ↔ i = p.index ∧ b.txs[i]? = some p.tx ∧ b.receipts[i]? = some p.receipt := by
  cases p with
  | mk index tx receipt =>
    simp only [pairAt,needIff,Verdict.ok.injEq,Pair.mk.injEq]
    constructor
    · rintro ⟨a,ha,r,hr,rfl,rfl,rfl⟩
      exact ⟨rfl,ha,hr⟩
    · rintro ⟨rfl,ha,hr⟩
      exact ⟨tx,ha,receipt,hr,rfl,rfl,rfl⟩

theorem pairIff (o : Codec) (h : Header) (sent : Nat) (b : Body) (p : Pair) :
    checkPair o h sent b = .ok p ↔ certified o h sent b p := by
  simp only [checkPair,passIff,needIff,shapeIff,beq_iff_eq,onlyIff,atIff,uniqueIff,
    show ∀ xs, fits maxListBytes xs = true ↔ legal xs from fitsIff maxListBytes]
  constructor
  · rintro ⟨⟨same,lower,upper⟩,⟨a,r⟩,roots,txs,rs,rfl,rfl,i,only,rfl,tx,receipt⟩
    exact ⟨same,lower,upper,txs,rs,roots,only,tx,receipt⟩
  · rintro ⟨same,lower,upper,txs,rs,roots,only,tx,receipt⟩
    exact ⟨⟨same,lower,upper⟩,_,roots,txs,rs,rfl,rfl,_,only,rfl,tx,receipt⟩

variable {o : Codec} {h : Header} {sent : Nat} {b : Body} {p : Pair}

theorem samePosition (ok : checkPair o h sent b = .ok p) :
    b.txs[p.index]? = some p.tx ∧ b.receipts[p.index]? = some p.receipt ∧
    o.digest p.tx = sent ∧ p.index < b.receipts.length ∧ p.index < maxItems := by
  obtain ⟨same,_,limit,_,_,_,⟨⟨tx,atTx,hash⟩,_⟩,t,r⟩ := (pairIff ..).mp ok
  rw [t] at atTx
  cases atTx
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp r
  exact ⟨t,r,hash,lt,by omega⟩

theorem duplicateRefused (i j : Nat) (a z : Blob) (diff : i ≠ j)
    (left : b.txs[i]? = some a) (right : b.txs[j]? = some z)
    (x : o.digest a = sent) (y : o.digest z = sent) :
    checkPair o h sent b ≠ .ok p := by
  intro ok
  have only := ((pairIff ..).mp ok).2.2.2.2.2.2.1.2
  exact diff ((only i a left x).trans (only j z right y).symm)

theorem sentBytes (ok : checkPair o h sent b = .ok p) (approved : Blob)
    (retained : o.digest approved = sent)
    (binding : o.digest p.tx = o.digest approved → p.tx = approved) :
    p.tx = approved ∧ b.receipts[p.index]? = some p.receipt := by
  have pair := samePosition ok
  exact ⟨binding (pair.2.2.1.trans retained.symm),pair.2.1⟩

theorem sameRoots {other : Body} {q : Pair}
    (first : checkPair o h sent b = .ok p) (second : checkPair o h sent other = .ok q)
    (txBinding : o.root b.txs = o.root other.txs → b.txs = other.txs)
    (receiptBinding : o.root b.receipts = o.root other.receipts → b.receipts = other.receipts) :
    p = q := by
  have one := ((pairIff ..).mp first).2.2.2.2.2.1
  have two := ((pairIff ..).mp second).2.2.2.2.2.1
  rw [one] at two
  obtain ⟨a,r⟩ := Prod.mk.inj (Option.some.inj two)
  have bodies : b = other := by
    have x := txBinding a
    have y := receiptBinding r
    cases b; cases other; simp_all
  subst other
  exact Verdict.ok.inj (first.symm.trans second)

end Ghost.Confirmation

#print axioms Ghost.Confirmation.passIff
#print axioms Ghost.Confirmation.needIff
#print axioms Ghost.Confirmation.thenIff
#print axioms Ghost.Confirmation.onlyIff
#print axioms Ghost.Confirmation.atIff
#print axioms Ghost.Confirmation.pairIff
#print axioms Ghost.Confirmation.samePosition
#print axioms Ghost.Confirmation.duplicateRefused
#print axioms Ghost.Confirmation.sentBytes
#print axioms Ghost.Confirmation.sameRoots

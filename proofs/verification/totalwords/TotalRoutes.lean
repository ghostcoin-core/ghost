import TotalAmounts

namespace Ghost.TotalWords

def readAmount (x : StorageWord) : Option Counter :=
  if highZero x 20 then some (set32 x) else none

def need (x y : Counter) : Counter :=
  let a := plus64 x.a y.a 0
  let b := plus64 x.b y.b a.2
  let c := plus64 x.c y.c b.2
  let d := plus64 x.d y.d c.2
  ⟨a.1, b.1, c.1, d.1⟩

def reserveAmount := words 250000000000000000

def coinCompare (out fee available : Counter) : Nat := (gtFlag (need out fee) available).val

def policyCompare (out fee available : Counter) : Nat := (gtFlag (need out fee) available).val

def dataCompare (available : Counter) : Nat := (gtFlag reserveAmount available).val

def acceptsCoin (s : Store) (out fee : Counter) : Prop :=
  ∃ available, hidden s = some available ∧ coinCompare out fee available = 0

def acceptsPolicy (s : Store) (out fee : Counter) : Prop :=
  ∃ available, hidden s = some available ∧ policyCompare out fee available = 0

def acceptsData (s : Store) : Prop :=
  ∃ available, hidden s = some available ∧ dataCompare available = 0

def deposit (v : Counter) : List Posting := [.credit v]

def depositData : List Posting := [.credit reserveAmount]

def revealData : List Posting := [.release reserveAmount]

def revealCoin (out fee : Counter) : List Posting := [.release (need out fee)]

def openSlot (out : Counter) : List Posting := [.release out, .lock out]

def revealPolicy (out fee : Counter) : List Posting :=
  (if value out = 0 then [] else openSlot out) ++ [.release fee]

def operate (s : Escrow.Slot) : Escrow.Request → List Posting
  | .pay v => [.take (words v)]
  | .recommit v => .take (words v) :: deposit (words v)
  | .debit _ _ v => [.take (words v)]
  | .close => [.take (words s.remaining)]

end Ghost.TotalWords

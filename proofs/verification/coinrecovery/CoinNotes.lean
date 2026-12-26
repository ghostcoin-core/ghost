namespace Ghost.CoinRecovery

-- Equality tokens stand for the concrete bytes after decoding. The result
-- of recomputation is an observation, including a possible legacy error.
structure Contents where
  number : Nat
  amount : Nat
  coinTag : Bool
  salt : Nat
  rebuilt : Option (Nat × Nat) -- commitment, marker
  deriving DecidableEq

inductive Reading where
  | unrelated
  | malformed
  | opened (note : Contents)
  deriving DecidableEq

structure Attempts where
  current : Reading
  padded : Bool
  legacy : Reading
  deriving DecidableEq

def readNote (tries : Attempts) : Reading :=
  match tries.current with
  | .unrelated => if tries.padded then tries.legacy else .unrelated
  | other => other

theorem fallback (tries : Attempts) (note : Contents) :
    readNote tries = .opened note ↔
    tries.current = .opened note ∨
      (tries.current = .unrelated ∧ tries.padded = true ∧ tries.legacy = .opened note) := by
  cases tries with
  | mk c p l => cases c <;> cases p <;> simp [readNote]

theorem malformedFirst (p : Bool) (l : Reading) :
    readNote ⟨.malformed,p,l⟩ = .malformed := rfl

inductive Event where
  | commit (salt value : Nat)
  | reveal (marker : Nat)
  deriving DecidableEq

def Event.spent : Event → Option Nat
  | .commit .. => none
  | .reveal key => some key

structure Record where
  tree : Nat
  position : Nat
  leaf : Nat
  event : Event
  attempts : Attempts
  deriving DecidableEq

structure Coin where
  number : Nat
  amount : Nat
  tree : Nat
  position : Nat
  leaf : Nat
  marker : Nat
  height : Nat
  deriving DecidableEq

inductive Reason where
  | malformed | notCoin | mismatch
  deriving DecidableEq

structure Discard where
  tree : Nat
  position : Nat
  reason : Reason
  deriving DecidableEq

inductive Decision where
  | skip
  | discard (item : Discard)
  | keep (coin : Coin)
  deriving DecidableEq

def agreed : Event → Contents → Bool
  | .commit salt value, n => salt == n.salt && value == n.amount
  | .reveal _, _ => true

def found (height : Nat) (r : Record) (n : Contents) (marker : Nat) : Coin :=
  ⟨n.number,n.amount,r.tree,r.position,r.leaf,marker,height⟩

def checkContents (height : Nat) (r : Record) (n : Contents) : Decision :=
  let reject := fun reason => Decision.discard ⟨r.tree,r.position,reason⟩
  if !n.coinTag then reject .notCoin else
  match n.rebuilt with
  | some (leaf,marker) =>
    if leaf == r.leaf && agreed r.event n then .keep (found height r n marker)
    else reject .mismatch
  | none => reject .mismatch

def inspectNote (height : Nat) (r : Record) : Decision :=
  match readNote r.attempts with
  | .unrelated => .skip
  | .malformed => .discard ⟨r.tree,r.position,.malformed⟩
  | .opened n => checkContents height r n

theorem contentsIff (h : Nat) (r : Record) (n : Contents) (c : Coin) :
    checkContents h r n = .keep c ↔ n.coinTag = true ∧ agreed r.event n = true ∧
      ∃ marker, n.rebuilt = some (r.leaf, marker) ∧ found h r n marker = c := by
  cases t : n.coinTag <;> cases a : n.rebuilt with
  | none => simp [checkContents,t,a]
  | some pair =>
    rcases pair with ⟨leaf,marker⟩
    by_cases eq : leaf = r.leaf <;> cases ok : agreed r.event n <;>
      simp [checkContents,t,a,eq,ok]

theorem openedIff (h : Nat) (r : Record) (c : Coin) :
    inspectNote h r = .keep c ↔
    ∃ n marker, readNote r.attempts = .opened n ∧ n.coinTag = true ∧
      agreed r.event n = true ∧ n.rebuilt = some (r.leaf,marker) ∧ found h r n marker = c := by
  cases e : readNote r.attempts <;> simp [inspectNote,e,contentsIff]

theorem skippedIff (h : Nat) (r : Record) :
    inspectNote h r = .skip ↔ readNote r.attempts = .unrelated := by
  cases e : readNote r.attempts <;> simp [inspectNote,e]
  unfold checkContents
  split <;> simp
  split <;> try simp
  split <;> simp

theorem discardedAt (h : Nat) (r : Record) (d : Discard)
    (bad : inspectNote h r = .discard d) : d.tree = r.tree ∧ d.position = r.position := by
  cases e : readNote r.attempts <;> simp [inspectNote,e] at bad
  · exact bad ▸ ⟨rfl,rfl⟩
  · unfold checkContents at bad
    split at bad
    · exact (Decision.discard.inj bad) ▸ ⟨rfl,rfl⟩
    · split at bad
      · split at bad
        · contradiction
        · exact (Decision.discard.inj bad) ▸ ⟨rfl,rfl⟩
      · exact (Decision.discard.inj bad) ▸ ⟨rfl,rfl⟩

theorem commitValue {r : Record} {salt value h : Nat} {c : Coin}
    (event : r.event = .commit salt value) (ok : inspectNote h r = .keep c) :
    c.amount = value := by
  obtain ⟨n,k,_,_,same,_,rfl⟩ := (openedIff _ _ _).mp ok
  simp [event,agreed] at same
  exact same.2.symm

end Ghost.CoinRecovery

#print axioms Ghost.CoinRecovery.fallback
#print axioms Ghost.CoinRecovery.malformedFirst
#print axioms Ghost.CoinRecovery.contentsIff
#print axioms Ghost.CoinRecovery.openedIff
#print axioms Ghost.CoinRecovery.skippedIff
#print axioms Ghost.CoinRecovery.discardedAt
#print axioms Ghost.CoinRecovery.commitValue

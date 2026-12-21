import Decimal

namespace Ghost.Units

def word (n : Nat) := encode 256 32 n
def clientWord (n : Nat) := List.replicate 16 0 ++ encode 256 16 n
def wide (ds : List Nat) :=
  if ds.length = 32 ∧ ds.take 16 = List.replicate 16 0 then some (value 256 (ds.drop 16)) else none

def readAmount (ds : List Nat) := (wide ds).bind fun v =>
  if v ≤ maximum then some v else none

def commitValue (ds : List Nat) :=
  if readAmount ds = some 0 then none else readAmount ds

variable {n m : Nat} {ds : List Nat}

theorem capacity : maximum+1 = 256^12 ∧ maximum < 256^16 ∧ maximum < 256^32 := by decide

theorem bytesOfAmount (ok : n ≤ maximum) : word n = List.replicate 20 0 ++ encode 256 12 n :=
  extend (by decide : 0 < 256) (by have := capacity.1; omega : n < 256^12) 20

theorem sameBytes (ok : n ≤ maximum) : word n = clientWord n :=
  extend (by decide : 0 < 256) (Nat.lt_of_le_of_lt ok capacity.2.1) 16

theorem highHalfZero (n : Nat) :
    (clientWord n).take 16 = List.replicate 16 0 ∧
    (clientWord n).drop 16 = encode 256 16 n := by
  have a := @List.take_left Nat (List.replicate 16 (0 : Nat)) (encode 256 16 n)
  have b := @List.drop_left Nat (List.replicate 16 (0 : Nat)) (encode 256 16 n)
  simp only [List.length_replicate] at a b
  exact ⟨a,b⟩

theorem readsWide (ok : n < 256^16) : wide (clientWord n) = some n := by
  have size : (clientWord n).length = 32 := by simp [clientWord,encodedLength]
  rw [wide,if_pos ⟨size,(highHalfZero n).1⟩,(highHalfZero n).2,exactWidth (by decide) ok]

theorem noChange (ok : n ≤ maximum) : readAmount (word n) = some n := by
  rw [readAmount,sameBytes ok,readsWide (Nat.lt_of_le_of_lt ok capacity.2.1)]
  simp [ok]

theorem identicalOnWire (n : Nat) (ok : n ≤ maximum) :
    value 256 (word n) = n ∧ (word n).length = 32 ∧ Valid 256 (word n) :=
  ⟨exactWidth (by decide) (Nat.lt_of_le_of_lt ok capacity.2.2),encodedLength _ _ _,
    encodedDigits (by decide) _ _⟩

theorem allConsumed (got : wide ds = some n) :
    ds.length = 32 ∧ ds.take 16 = List.replicate 16 0 ∧ value 256 ds = n := by
  unfold wide at got
  split at got
  · rename_i ok
    have zero : value 256 (List.replicate 16 0) = 0 := by decide
    refine ⟨ok.1,ok.2,?_⟩
    have cat := concatenate 256 (ds.take 16) (ds.drop 16)
    rw [List.take_append_drop,ok.2,zero,Nat.zero_mul,Nat.zero_add] at cat
    exact cat.trans (Option.some.inj got)
  · contradiction

theorem noTruncation (got : readAmount ds = some n) :
    ds.length = 32 ∧ value 256 ds = n ∧ n ≤ maximum := by
  unfold readAmount at got
  cases wideOk : wide ds with
  | none => simp [wideOk] at got
  | some v =>
    rw [wideOk,Option.bind_some] at got
    split at got
    · rename_i ok
      have h := allConsumed wideOk
      cases Option.some.inj got
      exact ⟨h.1,h.2.2,ok⟩
    · contradiction

theorem outsideWord (tooLarge : maximum < n) (fits : n < 256^32) :
    readAmount (word n) = none := by
  cases read : readAmount (word n) with
  | none => rfl
  | some v =>
    have h := noTruncation read
    have eq : value 256 (word n) = n := exactWidth (by decide) fits
    omega

theorem cannotAlias (a : n ≤ maximum) (b : m ≤ maximum)
    (same : word n = word m) : n = m :=
  injectiveWord (by decide) n m (Nat.lt_of_le_of_lt a capacity.2.2)
    (Nat.lt_of_le_of_lt b capacity.2.2) same

theorem positiveWord (ok : n ≤ maximum) (nonzero : 0 < n) :
    commitValue (word n) = some n := by
  simp [commitValue,noChange ok,Nat.ne_of_gt nonzero]

theorem userToWire (p : Parts) (accepted : pay p = some n) :
    commitValue (word (units p)) = some n ∧
    readAmount (word (units p)) = some n ∧
    word (units p) = clientWord n ∧
    parse (formatUnits n) = some (units p) := by
  obtain ⟨_,pos,ok,same⟩ := (positiveOnly _ _).mp accepted
  rw [same]
  exact ⟨positiveWord ok pos,noChange ok,sameBytes ok,roundTrip ok⟩

theorem changedAmount (p : Parts) (accepted : pay p = some n)
    (other : m ≤ maximum) (different : m ≠ n) :
    word (units p) ≠ word m ∧ formatUnits n ≠ formatUnits m := by
  obtain ⟨_,_,ok,same⟩ := (positiveOnly _ _).mp accepted
  rw [same]
  exact ⟨fun h => different (cannotAlias ok other h).symm,
    fun h => different (displayFaithful ok other h).symm⟩

end Ghost.Units

#print axioms Ghost.Units.capacity
#print axioms Ghost.Units.bytesOfAmount
#print axioms Ghost.Units.sameBytes
#print axioms Ghost.Units.highHalfZero
#print axioms Ghost.Units.readsWide
#print axioms Ghost.Units.noChange
#print axioms Ghost.Units.identicalOnWire
#print axioms Ghost.Units.allConsumed
#print axioms Ghost.Units.noTruncation
#print axioms Ghost.Units.outsideWord
#print axioms Ghost.Units.cannotAlias
#print axioms Ghost.Units.positiveWord
#print axioms Ghost.Units.userToWire
#print axioms Ghost.Units.changedAmount

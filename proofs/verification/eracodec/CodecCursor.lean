import CodecSections
import CodecInterval

namespace Ghost.EraCodec

inductive Event where
  | ending
  | indexError (e : Fault)
  | fieldError (e : Fault)
  | ready (record : Streams Nat)
  deriving DecidableEq

-- A page describes the responses for a single call to Next. A later
-- retry can have a different result at the same index.
structure Page where
  start : Nat
  count : Nat
  index : Nat → Except Fault Int
  read : Read

def classify (result : Capture) (valid : result.error = none → result.parts.length = 4) : Event :=
  match h : result.error with
  | some e => .fieldError e
  | none => by
    have len := valid h
    exact .ready ⟨result.parts[0], result.parts[1], result.parts[2], result.parts[3]⟩

theorem allParts (read : Read) (off : Int)
    (ok : (scan read off fields).error = none) (i : Nat) (h : i < 4) :
    i < (scan read off fields).parts.length := by
  rw [(exactRecord read off ok).2]
  exact h

def arrive (p : Page) (n : Nat) : Event :=
  if exhausted p.start p.count n then .ending
  else
    match p.index n with
    | .error e => .indexError e
    | .ok off => classify (scan p.read off fields) (fun ok => (exactRecord _ _ ok).2)

def directArrival (p : Page) (n : Nat) : Event :=
  match p.index n with
  | .error e => .indexError e
  | .ok off => classify (direct p.read off) (by
    rw [←sameSections]
    exact fun ok => (exactRecord _ _ ok).2)

-- The corrected reference compares the mathematical interval. Only the
-- historical reader reduced the exclusive end to uint64 before comparing.
def referenceArrival (p : Page) (n : Nat) : Event :=
  if n < p.start ∨ p.start + p.count ≤ n then .ending else directArrival p n

def wrappedArrival (p : Page) (n : Nat) : Event :=
  if wrappedEnd p.start p.count n then .ending else directArrival p n

theorem sameArrival (p : Page) (n : Nat) : arrive p n = referenceArrival p n := by
  simp [arrive, referenceArrival, directArrival, exactStop, sameSections]

theorem ordinaryArrival (p : Page) (n : Nat) (initial : p.start ≤ n)
    (ordinary : p.start + p.count < modulus) : arrive p n = wrappedArrival p n := by
  rw [sameArrival]
  simp [referenceArrival, wrappedArrival, ordinaryAgreement _ _ _ initial ordinary, exactStop]

structure Step where
  more : Bool
  next : Nat
  error : Option Fault
  value : Option (Streams Decoder)
  deriving DecidableEq

def step (typed : Bool) (prior : Option (Streams Decoder)) (n : Nat) : Event → Step
  | .ending => ⟨false,n,none,none⟩
  | .indexError e => ⟨moreIndex,n,some e,none⟩
  | .fieldError e => ⟨moreField,n,some e,none⟩
  | .ready s => ⟨moreSuccess,advance n,none,some (bind typed prior s)⟩

theorem endClear (typed : Bool) (old : Option (Streams Decoder)) (n : Nat) :
    step typed old n .ending = ⟨false,n,none,none⟩ := rfl

theorem indexClear (typed : Bool) (old : Option (Streams Decoder)) (n : Nat) (e : Fault) :
    step typed old n (.indexError e) = ⟨false,n,some e,none⟩ := rfl

theorem fieldClear (typed : Bool) (old : Option (Streams Decoder)) (n : Nat) (e : Fault) :
    step typed old n (.fieldError e) = ⟨true,n,some e,none⟩ := rfl

theorem position (n : Nat) (bounded : n < 2^64) : number (advance n) = n := by
  unfold number advance modulus
  omega

theorem nextReady (typed : Bool) (old : Option (Streams Decoder)) (n : Nat) (s : Streams Nat)
    (bounded : n+1 < 2^64) :
    step typed old n (.ready s) = ⟨true,n+1,none,some (bind typed old s)⟩ := by
  simp [step,moreSuccess,advance,modulus,Nat.mod_eq_of_lt bounded]

theorem errorValue (e : Fault) : reported (some e) = none ↔ e = .eof := by
  cases e <;> simp [reported]

structure Output where
  more : Bool
  next : Nat
  current : Nat
  error : Option Fault
  value : Option (Streams Start)
  deriving DecidableEq

def observe (s : Step) : Output :=
  ⟨s.more,s.next,number s.next,reported s.error,s.value.map (Streams.map visible)⟩

def original (n : Nat) : Event → Output
  | .ending => ⟨false,n,(n+2^64-1)%2^64,none,none⟩
  | .indexError e =>
    ⟨false,n,(n+2^64-1)%2^64,if e = .eof then none else some e,none⟩
  | .fieldError e =>
    ⟨true,n,(n+2^64-1)%2^64,if e = .eof then none else some e,none⟩
  | .ready s =>
    let j := (n+1)%2^64
    ⟨true,j,(j+2^64-1)%2^64,none,some (s.map (fun src => visible (fresh src)))⟩

theorem sameStep (typed : Bool) (old : Option (Streams Decoder)) (n : Nat) (event : Event) :
    observe (step typed old n event) = original n event := by
  cases event with
  | ending => rfl
  | indexError e => cases e <;> rfl
  | fieldError e => cases e <;> rfl
  | ready s =>
    simp only [observe,step,original,Option.map_some,eachStream]
    rfl

theorem sameCall (typed : Bool) (old : Option (Streams Decoder)) (n : Nat) (p : Page) :
    observe (step typed old n (arrive p n)) = original n (referenceArrival p n) := by
  rw [sameArrival,sameStep]

#print axioms allParts
#print axioms sameArrival
#print axioms ordinaryArrival
#print axioms endClear
#print axioms indexClear
#print axioms fieldClear
#print axioms position
#print axioms nextReady
#print axioms errorValue
#print axioms sameStep
#print axioms sameCall

end Ghost.EraCodec

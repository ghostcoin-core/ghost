import IntrinsicEntry

namespace Ghost.Intrinsic

abbrev Runs := List (Nat × UInt8)

-- Keep long zero-padded initialization code compact in kernel fixtures.
def expand (runs : Runs) := runs.flatMap fun pair => List.replicate pair.1 pair.2
def runLength (runs : Runs) := (runs.map Prod.fst).sum
def runNZ (runs : Runs) := (runs.map fun pair => if pair.2 = 0 then 0 else pair.1).sum

theorem repeated (n start : Nat) (b : UInt8) :
    (List.replicate n b).foldl byteStep start = start + (if b = 0 then 0 else n) := by
  induction n generalizing start with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    by_cases z : b = 0 <;> simp [byteStep, z] <;> omega

theorem decoded (runs : Runs) (start : Nat) :
    (expand runs).length = runLength runs ∧
    (expand runs).foldl byteStep start = start + runNZ runs := by
  induction runs generalizing start with
  | nil => simp [expand, runLength, runNZ]
  | cons p rest ih =>
    change (List.replicate p.1 p.2 ++ expand rest).length = _ ∧
      (List.replicate p.1 p.2 ++ expand rest).foldl byteStep start = _
    rw [List.length_append, List.length_replicate, List.foldl_append, repeated, (ih 0).1, (ih _).2]
    simp [runLength, runNZ, Nat.add_assoc]

def compact (runs : Runs) (keys : List Nat) : Counts :=
  ⟨runLength runs, runNZ runs, keys.length, keys.sum⟩

theorem compactExact (runs : Runs) (access : List Access) :
    compact runs (access.map fun a => a.keys.length) = measure (expand runs) access := by
  simp [compact, measure, (decoded runs 0).1, (decoded runs 0).2, (keySum access 0).1]

structure Trial where
  kind : Kind
  scheme : Nat
  dest : Destination
  limit : Nat
  value : Nat
  runs : Runs
  keys : List Nat
  envelopeBytes : Nat

structure Report where
  basic : Nat
  premium : Nat
  intrinsic : Nat
  status : Verdict
  balance : Nat
  pool : Nat
  initial : Nat
  left : Nat
  used : Nat
  deriving DecidableEq, Repr

def Trial.bid (t : Trial) : Ghost.GasFees.Offer := ⟨t.limit, 12, 2, 5, t.value⟩
def Trial.fields (t : Trial) := compact t.runs t.keys
def funds : Nat := 1000000000000000000
def pool : Nat := 4000000

-- Successful fixtures run no additional charged instructions.
def predict (t : Trial) : Option Report := do
  let x := t.fields
  let fee ← extra t.kind t.scheme
  let gas ← projected t.dest x fee
  let result := stage t.dest x fee t.bid funds pool
  let s := result.purchase
  let used := if result.verdict = .ready then gas else 0
  return ⟨raw t.dest x, fee, gas, result.verdict, s.balance, s.pool, s.initial, s.left, used⟩

end Ghost.Intrinsic

#print axioms Ghost.Intrinsic.repeated
#print axioms Ghost.Intrinsic.decoded
#print axioms Ghost.Intrinsic.compactExact

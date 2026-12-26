import HeaderMachine

namespace Ghost.HeaderParse

abbrev Runs := List (UInt8 × Nat)
def expandBytes (runs : Runs) : Bytes := runs.flatMap fun run => List.replicate run.2 run.1

structure Observation where
  parent : Bytes
  difficulty : Bytes
  number : Nat
  timestamp : Nat
  tx : Bytes
  receipt : Bytes
  fees : Option (Nat × Nat × Nat)
  spans : List (Nat × Nat)
  deriving DecidableEq

abbrev HeaderCase := Runs × Result Observation
abbrev PrefixCase := Runs × Option (Bool × Nat × Nat × Nat)

def prefixAgrees (sample : PrefixCase) : Bool :=
  let got := (readPart (expandBytes sample.1)).map (fun (p,tail) =>
    (p.list,p.prelude.length,p.value.length,tail.length))
  decide (got = sample.2)

def recordedSpans (raw : Bytes) : List (Nat × Nat) :=
  match machine (2^32-1) raw with
  | some s => s.saved.map (fun s => (s.start,s.len))
  | none => []

def marker : Digest := fun _ => List.replicate 32 42

def headerAgrees (sample : HeaderCase) : Bool :=
  let raw := expandBytes sample.1
  decide (machineDecode (2^32-1) raw = decode raw) &&
  match sample.2 with
  | .error e =>
    decide (parse marker raw = .error e) &&
    decide (executionRoots raw = .error e) &&
    decide (receiptHeader marker raw = .error e) &&
    decide (feeFields raw = none)
  | .ok o =>
    let f : Fields := ⟨marker raw,o.parent,o.difficulty,o.number,o.timestamp⟩
    decide (parse marker raw = .ok ⟨raw,f⟩) &&
    decide (executionRoots raw = .ok (o.tx,o.receipt)) &&
    decide (receiptHeader marker raw = .ok (f,o.receipt)) &&
    decide (feeFields raw = o.fees) &&
    decide (recordedSpans raw = o.spans)

end Ghost.HeaderParse

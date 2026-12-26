import PlanResult

namespace Ghost.RestorePlan

structure Fixture where
  count : Nat
  base : Nat
  decoys : Nat
  mode : Nat
  mark : Nat
  deriving DecidableEq

def tagId (n : Nat) := (n+1) * 2^112
def markerId (n : Nat) := n * 2^240

def hintList (f : Fixture) (record : Nat) : List Hint :=
  [⟨0,0,1⟩,⟨0,0,8256⟩] ++
    if 0 < record ∧ record ≤ f.count then
      let n := record-1
      (List.range (f.decoys+1)).reverse.map fun d => ⟨tagId n,f.base + 64*n + d,55+d⟩
    else []

def markList (f : Fixture) : List Mark :=
  [⟨markerId 8,5⟩,⟨markerId 6,8193⟩,⟨markerId 4,100⟩,⟨markerId 6,8256⟩] ++
    if f.mark = 0 then [⟨markerId 7,12288⟩,⟨markerId 7,20000⟩] else []

def reply (f : Fixture) (req : Request) : Answer :=
  let p := req.record
  match req.shape.kind with
  | .probe => if f.mode = 9 ∨ f.mode = 11 then .record 0 else .hints (hintList f p)
  | .note => if f.mode = 8 then .record 0 else .note (if f.mode = 1 then 379 else 380) p
  | .coinLeaves => .leaves (if f.mode = 2 then [] else (List.range 64).map (fun i => 64*p+i))
  | .markerHint => if f.mark = 2 then .record 0 else .markers (markList f)
  | _ => .record req.shape.slot

def contents (f : Fixture) (p : Nat) : Contents :=
  let rel := p - f.base
  ⟨decide (f.mode ≠ 5),rel / 64 + (if f.mode = 4 then 1 else 0),
   p + (if rel % 64 < f.decoys then 1 else 0)⟩

def fixture (f : Fixture) : Observations where
  tag := tagId
  lookupBuckets := if f.mode = 9 then 0 else 65536
  markerBuckets := if f.mode = 9 then 0 else 65536
  overflowBuckets := if f.mode = 9 then 0 else 32768
  random := (· + 1)
  count := fun s => if f.mode = 9 then 0 else
    match s.database with
    | .lookupHints | .markerHints => 65536
    | .hintOverflow => 32768
    | _ => 2^20
  draw := fun _ => 5
  fetch := reply f
  openNote := fun _ p =>
    if f.mode = 3 ∨ f.mode = 6 then .unauthentic
    else if f.mode = 10 then .other
    else .ok (contents f p)
  unpad := fun p => if f.mode = 6 then none else some p
  openShort := fun _ p => some (contents f p)
  marker := fun _ => markerId 7
  commitment := Contents.token

structure Log where
  result : Outcome
  records : List Nat
  deriving DecidableEq

structure Summary where
  logs : List Log
  final : Outcome
  verified : Option Contents
  skipped : Skips
  deriving DecidableEq

def code (p : Nat) (pad : Bool) := 2*p + (if pad then 1 else 0)

theorem codeExact (x y : Nat) (a b : Bool) : code x a = code y b ↔ x = y ∧ a = b := by
  cases a <;> cases b <;> simp [code] <;> omega

def log (s : Session) : Log :=
  ⟨s.probed,s.exchanges.map (fun e => code e.request.record e.padding)⟩

def summary (r : Walk) : Summary := ⟨r.sessions.map log,r.probed,r.verified,r.skipped⟩

def sessionMatches (x : Fixture × Log) := decide (log (session (fixture x.1) []) = x.2)
def walkMatches (x : Fixture × Nat × Summary) :=
  decide (summary (restore (fun _ => fixture x.1) x.2.1) = x.2.2)

#print axioms codeExact

end Ghost.RestorePlan

import TreeReuse

namespace Ghost.CanonicalTrees

-- The two branches share their first a blocks. Each code specifies a
-- public list, its commitments and spend positions in the native fixture.
def original : List Nat := [1,0,22,0,13,0]
def label (a h : Nat) := h + (if h ≤ a then 60 else 140)
def countFor (c : Nat) :=
  if 1 ≤ c ∧ c < 10 ∨ 20 ≤ c ∧ c < 30 then 1
  else if 30 ≤ c ∧ c < 40 then 2 else 0

def make (a h start c : Nat) : Block :=
  let n := countFor c
  let spend := 10 ≤ c ∧ c < 40
  ⟨h,label a h,start,List.replicate n (1+c%3), List.range' (10+c) n,
     if spend then [c%10] else [], if spend then [if n > 0 then some start else none] else [],
     some h⟩

def fixtureBlocks (a h start : Nat) : List Nat → List Block
  | [] => []
  | c::cs => make a h start c :: fixtureBlocks a (h+1) (start+countFor c) cs

def editBody (e : Nat) (b : Block) : Block :=
  match e with
  | 2 => {b with hash := 4}
  | 5 => {b with leaves := b.leaves ++ [8]}
  | 6 => {b with appended := b.appended ++ [none]}
  | 7 => {b with start := b.start+1}
  | 8 => {b with tags := b.tags ++ [0], leaves := b.leaves ++ [19]}
  | 9 => {b with markers := b.markers ++ [0], appended := b.appended ++ [none]}
  | 10 => {b with markers := b.markers ++ [9], appended := b.appended ++ [some sentinelLimit]}
  | 11 => {b with markers := b.markers ++ [9,9], appended := b.appended ++ [none,none]}
  | 15 => {b with height := b.height+1}
  | _ => b

def request (bs : List Block) (a edit : Nat) : List Block :=
  let xs := bs.drop a
  if edit = 17 then [make 1 1 0 1]
  else if edit = 16 then xs.dropLast
  else xs.map fun b => if b.height = bs.length then editBody edit b else b

def slot (p : Option Nat) := (p.map (·+1)).getD 0

-- Assign opaque labels by row sequence in this small fixture. Rust also
-- compares independently materialized and incremental trees and witnesses.
def observations (s : Forest) : Roots :=
  ⟨s.coins.foldl (fun acc c => acc*256+c.2) 0,
   s.coins.foldl (fun acc c => acc*4+c.1) 0,
   s.spends.foldl (fun acc p => acc*256+p.1*16+slot p.2) 0,0⟩

def fixtureRoots (bs : List Block) (edit h : Nat) : Option Roots :=
  let rows := bs.take h
  let r := observations ⟨rows.flatMap pairs,rows.flatMap payments⟩
  let fault := if h = bs.length then edit else 0
  if fault = 3 then none else
    some ⟨r.coin + (if fault = 12 then 1 else 0),r.index + (if fault = 13 then 1 else 0),
         r.marker + (if fault = 14 then 1 else 0), if fault = 4 then 100 else h⟩

def exampleProof (bs : List Block) (a score lo edit : Nat) : Proof :=
  let inside := fun h => decide ((lo = 0 ∨ lo < h) ∧ h ≤ bs.length)
  { network := (if edit = 18 then 4 else 60, if edit = 1 then 2 else 1)
    linked := lo
    tip := bs.length
    tipHash := label a bs.length
    hashAt := fun h => if lo ≤ h ∧ h ≤ bs.length then some (label a h) else none
    headerAt := inside
    rootsAt := fun h => if inside h then fixtureRoots bs edit h else none
    workAt := fun h => if h ≤ a then 1 else if score = 255 then 2^128 - 1 else score
    actual := observations }

def saved (size : Nat) :=
  let bs := fixtureBlocks 6 1 0 original
  (cachedFollow (genesis 60 size) (exampleProof bs 6 1 0 0) bs).2

def reason : Problem → Nat
  | .blockHash => 1 | .roots => 2 | .digest => 3 | .counts => 4 | .start => 5
  | .zero => 6 | .position => 7 | .full => 8 | .duplicate => 9
  | .coinRoot => 10 | .indexRoot => 11 | .markerRoot => 12

def describe (base : Nat) : Report → List Nat
  | .stop .unchanged => [0]
  | .extended k => [1,k]
  | .reorganised a lost k => [2,a,lost.length] ++ lost ++ [k]
  | .stop (.kept a) => [3,a]
  | .stop .network => [4]
  | .stop .tooDeep => [5,base]
  | .stop .noCommon => [6]
  | .stop (.blocks a b) => [7,a,b]
  | .refuse h e => [8,h,reason e]
  | .stop (.attach _) => [9]

def summaryOf (s : Local) : List Nat :=
  [s.checkpoint,s.hash,tip s,tipHash s,s.window,s.journal.length] ++
    s.journal.flatMap (fun c => [c.block.hash,(c.before.map Snapshot.indexLen).getD 0,
        (c.before.map Snapshot.markerLen).getD 0]) ++
    [s.current.coins.length,s.current.spends.length] ++
    (List.range' 1 9).flatMap (fun m =>
      match s.current.spends.find? (·.1 == m) with
      | some p => [m,slot p.2]
      | none => [])

def followCase (size a score lo edit : Nat) (codes : List Nat) : List Nat :=
  let s := saved size
  let bs := fixtureBlocks a 1 0 (original.take a ++ codes)
  let result := cachedFollow s (exampleProof bs a score lo edit) (request bs a edit)
  describe s.checkpoint result.1 ++ summaryOf result.2

def observedWitness (h m edit : Nat) : Witness :=
  if edit = 6 ∨ edit = 7 then ⟨none,false⟩
  else if m = 2 ∧ h ≥ 3 then ⟨some (1,some 1),false⟩
  else if m = 3 ∧ h ≥ 5 then ⟨some (2,none),false⟩
  else ⟨none,true⟩

def resultRow (m : Nat) (q : Proof) : Reply → List Nat
  | .ok c =>
    let found := match c.status with
      | .unspent => [0]
      | .snapshot pos val => [1,pos,slot val]
      | .later h => [2,h]
    let read := fun key p => if statusFor c key p = some c.status then 1 else 0
    found ++ [c.snapshot,c.tip,c.hash, read m q,read 9 q,
      read m {q with network := (60,2)},read m {q with tipHash := 7},read m {q with tip := 7}]
  | .bad (.missing h) => [3,h]
  | .bad (.roots h) => [4,h]
  | .bad (.count n k) => [5,n,k]
  | .bad (.digest h) => [6,h]
  | .bad .witness => [7]

def keepCase (h m edit : Nat) : List Nat :=
  let bs := fixtureBlocks 6 1 0 original
  let change := if edit = 4 then 3 else if edit = 5 ∨ edit = 7 then 4 else 0
  let base := exampleProof bs 6 1 (if edit = 1 then h else 0) change
  let q := {base with rootsAt := fun i => if edit = 2 ∧ i = h then none else base.rootsAt i}
  let later := (bs.drop h).map fun b => Later.mk b.digest b.markers
  let answer := if edit = 3 then later.dropLast else later
  resultRow m q (keepUp m q h (observedWitness h m edit) answer)

end Ghost.CanonicalTrees

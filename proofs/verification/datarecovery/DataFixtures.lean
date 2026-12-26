import DataSpends

namespace Ghost.DataRecovery
open Ghost.Recovery

def predecessor : Predecessor := fun pos m =>
  ((List.range m).reverse.find? (fun k => (pos k).isSome)).getD 0

def sampleLeaf (n pos : Nat) : Entry :=
  let leaf := if n = 15 then 1 else if n = 18 then 0 else n
  let fingerprint := if n = 14 then 7 else leaf
  let note : Note := ⟨true, if n = 12 then 1 else 0,0,true,if n = 13 then 9 else 8,n+10⟩
  let decode := if n = 10 then Decode.foreign else if n = 11 then .malformed
    else .opened ⟨note,fingerprint,if fingerprint = 17 then 0 else fingerprint⟩
  ⟨if n = 19 then 1 else 0,if n = 16 then pos+1 else pos,⟨some 8,leaf⟩,leaf != 0,decode⟩

def events (pos : Nat) : List Nat → List Event
  | [] => []
  | n::ns =>
    if n < 20 then dataLog true (.commit (sampleLeaf n pos)) 436 0 :: events (pos+1) ns
    else if n = 30 then events pos ns
    else
      let tags := if n = 34 then Topics.other else .reveal (n % 10)
      let first := if n = 31 then 3 else if n ≥ 40 then 2 else 1
      dataLog (n != 33) tags (if n = 32 then 20 else 21) first :: events pos ns

def hashAt (fork : Bool) (n : Nat) := if fork && n > 1 then 100+n else 60+n

def plan (fork : Bool) (target fault tip : Nat) : Plan :=
  ⟨if fault = 10 then 2 else 1,7,⟨tip,hashAt fork tip⟩,
    fun n => if n = 1 && fault = 13 then some 32 else some (hashAt fork n),
    target, fault != 7 && decide (target+2 ≤ tip),
    if fault = 8 then 240 else target, if fault = 9 then 240 else 100+tip, id⟩

def frame (fork : Bool) (edit h pos : Nat) (codes : List Nat) : Frame :=
  ⟨⟨h,hashAt fork h⟩,if edit = 2 then 23 else hashAt fork (h-1),edit != 3,edit != 1,
   events pos codes,
   if edit = 4 then none else some (if edit = 5 then 238 else h, if edit = 6 then 239 else 100+h),
   (h,100+h)⟩

def frames (fork : Bool) (fault h pos : Nat) : List (List Nat) → List Frame
  | [] => []
  | codes::rest =>
    let edit := if rest.isEmpty then fault else 0
    if edit = 11 then [] else
    frame fork edit h pos codes ::
      frames fork fault (h+1) (pos + (codes.filter (· < 20)).length) rest

def base := genesis 60 0 100
def seed := (step predecessor (plan false 1 0 3) base (frame false 0 1 0 [1,3,2,24])).state

def errorCode : Option Error → Nat
  | none => 0
  | some .chain => 1
  | some .header => 2
  | some .receipt => 3
  | some (.marker .zero) => 4
  | some (.marker .duplicate) => 5
  | some (.marker .exhausted) => 6
  | some .tree => 7
  | some .spends => 8
  | some .settled => 9
  | some (.note .missingSalt) => 10
  | some (.note .malformed) => 11
  | some (.note .invalid) => 12
  | some (.note .mismatch) => 13
  | some (.note .conflict) => 14

def observeRow (r : Record) : List Nat :=
  let spent := match r.stored.status with
    | .spent i => i
    | .unspent => 0
  [r.item.commitment,r.item.marker,r.item.length,r.item.position,spent,r.stored.purpose.getD 0]

def trialCase (prior : Bool) (target fault : Nat) (groups : List (List Nat)) : List Nat :=
  let old := if prior then seed else base
  let q := plan prior target fault (groups.length + old.boundary.height)
  let history := frames prior fault (old.boundary.height+1) old.scan.count groups
  let out := refresh predecessor 1 q old history
  let saved := out.saved
  [errorCode out.error,out.rows.length] ++ out.rows.flatMap observeRow ++
    [saved.boundary.height,saved.scan.count,saved.scan.items.length,saved.index.markers.length] ++
    ((saved.index.markers.zip saved.index.purposes).flatMap fun (m,p) => [m,p])

def rolloverCase (code : Nat) (inside : Bool) : List Nat :=
  let s : Scan := {cursor := some (0,2^32-1), count := 2^32-1, lastHeight := 8}
  let target := if inside then 10 else 9
  let action := appendEntry s 9 target (sampleLeaf code (2^32-1)) >>= fun t =>
    appendEntry t 10 target {sampleLeaf 3 0 with tree := 1}
  match action with
  | none => [3]
  | some t => [errorCode (t.pending.map Error.note), t.count] ++ t.items.map Opening.marker

theorem seedIsSaved : (refresh predecessor 1 (plan false 1 0 3) base
    (frames false 0 1 0 [[1,3,2,24],[5,41],[22,6]])).saved = seed := by
  apply (successRetainsSelection (xs := []) (s := base) initialAligned
    (q := plan false 1 0 3) (pred := predecessor) (network := 1)
    (fs := frames false 0 1 0 [[1,3,2,24],[5,41],[22,6]]) (by decide)).1

#print axioms seedIsSaved

end Ghost.DataRecovery

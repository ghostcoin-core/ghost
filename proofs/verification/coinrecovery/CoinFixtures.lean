import CoinReplay
import CoinObserved

namespace Ghost.CoinRecovery.Fixtures

-- Read the synthetic observations recorded by the Rust executable. The
-- labels determine decoder responses and public input, never a decision.
def event (position code : Nat) : Record :=
  match Observed.facts[code]? with
  | some [how,id,amount,rule,leaf,salt,value,spentKey,offset] =>
    let note : Contents := ⟨id, amount, how != 3, 1, some (id,id % 100)⟩
    let current : Reading := match how with
      | 0 | 4 | 5 | 6 => .unrelated
      | 2 => .malformed
      | _ => .opened note
    let legacy : Reading := match how with
      | 2 | 4 | 6 => .opened { note with rebuilt := if rule = 0 then note.rebuilt else none }
      | 1 | 5 => .malformed
      | _ => .unrelated
    let kind := if salt = 0 then Event.reveal spentKey else Event.commit salt value
    ⟨0,position+offset,leaf,kind,⟨current,how != 6,legacy⟩⟩
  | _ => ⟨0,0,0,.reveal 0,⟨.unrelated,false,.unrelated⟩⟩

abbrev Groups := List (List Nat)

def blockHash (fork : Bool) (h : Nat) :=
  if h = 0 then 200 else if fork && h > 2 then h+60 else h+10

def selected (fork : Bool) (n index fault : Nat) : Chain :=
  let known := fun h =>
    if (fault == 11 && h == n) || (fault == 18 && h == index) then none
    else if fault == 8 && h == index then some 222 else some (blockHash fork h)
  let tip := if fault = 11 then 207 else blockHash fork n
  let roots := if fault = 15 then none else some (fault != 13,fault != 14)
  ⟨if fault = 12 then 2 else 1,⟨n,tip⟩,known,roots⟩

def packets (fork : Bool) (index fault : Nat) (h position : Nat) : Groups → List Packet
  | [] => []
  | group :: tail =>
    let issue := if index = h then fault else 0
    let fields : Packet := {
      atBlock := ⟨if issue = 7 then h+1 else h,blockHash fork h⟩
      parent := if issue = 6 then 250 else blockHash fork (h-1)
      root := h
      records := group.zipIdx.map (fun row => event (position + row.2) row.1)
      header := issue != 1, recovered := issue != 2, receipts := issue != 3
      coinOK := issue != 4 && issue != 19, markerOK := issue != 5 && issue != 19 }
    fields :: packets fork index fault (h+1) (position+group.length) tail

def inputs (fork : Bool) (groups : Groups) (index fault : Nat) : List Packet :=
  let items := packets fork index fault 1 0 groups
  let history := match fault with
    | 9 => items.dropLast
    | 10 => items ++ items.getLast?.toList
    | _ => items
  history.drop (if fork then 2 else 0)

def problemCode : Problem → Nat
  | .chain => 1
  | .header => 2
  | .receipts => 3
  | .sequence => 4
  | .leaf => 5
  | .zero => 6
  | .duplicate => 7
  | .coinRoot => 8
  | .markerRoot => 9
  | .conflict => 10
  | .context => 11
  | .full => 12

def reasonCode : Reason → Nat
  | .malformed => 1
  | .notCoin => 2
  | .mismatch => 3

def entry (h : History) (c : Coin) (i : Nat) :=
  let decision := status h.view c
  let anchor := match decision with
    | .spent => [1,0]
    | .empty => [2,0]
    | .waiting => [3,0]
    | .settled a => [4,a.height]
  let path := if h.data.frozen.contains i then some i else none
  let owned := match ownedAt h.scope h.scope decision path with
    | some (some _) => 1
    | _ => 0
  [c.number,c.position,c.amount,c.height,c.marker] ++ anchor ++ [owned]

def encoding (count : Nat) : Answer → List Nat
  | .failed e => [e.consumed,problemCode e.reason,e.height]
  | .history h =>
    let coins := h.data.book.coins
    let discarded := h.data.book.discarded
    [count,0,coins.length] ++ coins.zipIdx.flatMap (fun row => entry h row.1 row.2) ++
      [discarded.length] ++ discarded.flatMap (fun d => [d.tree,d.position,reasonCode d.reason])

def snapshot (s : Session) :=
  let state := s.saved.snapshot
  let log := state.progress.log
  [s.saved.last.height+1,log.length+1,state.progress.width,state.data.book.coins.length,
    state.data.book.discarded.length,state.data.pending.length] ++
    log.flatMap (fun row => [row.1,row.2])

def first : Session := initial 1 7 200

def full (groups : Groups) (index fault : Nat) :=
  refresh first (selected false groups.length index fault) (inputs false groups index fault)

def runFull (groups : Groups) (index fault : Nat) :=
  encoding (inputs false groups index fault).length (full groups index fault).2

def start : Groups := [[1,9],[4,16],[5],[]]

def prior : Session := (full start 0 0).1

def runRefresh (tail : Groups) (index fault : Nat) :=
  let groups := start.take 2 ++ tail
  let blocks := inputs true groups index fault
  let result := refresh prior (selected true groups.length index fault) blocks
  (encoding blocks.length result.2,snapshot result.1)

def runRollover : List Nat :=
  let near : Progress := { count := capacity-1, lastHeight := 1, width := capacity-1 }
  let old : Session := ⟨1,7,⟨⟨1,11⟩,{progress := near},none⟩⟩
  let blocks := (List.range 5).map fun i =>
    let h := i+2
    let rows := match h with
      | 2 => [event (capacity-1) 1]
      | 3 => [{ event 0 16 with tree := 1 }]
      | _ => []
    { atBlock := ⟨h,h+10⟩, parent := h+9, root := min h 3, records := rows : Packet }
  encoding 0 (refresh old (selected false 6 0 0) blocks).2

def scansMatch := Observed.scans.all fun (groups,index,fault,out) =>
  runFull groups index fault == out

def updatesMatch := Observed.refreshes.all fun (tail,index,fault,out,saved) =>
  runRefresh tail index fault == (out,saved)

def choicesMatch := Observed.choices.all fun row =>
  match row with
  | [tip,current,closed,kind] =>
    let now := if current = 0 then none else some (Anchor.mk current 1)
    let prior := if closed = 0 then none else some (Anchor.mk closed 2)
    ((choose tip 2 now prior).map Anchor.root).getD 0 == kind
  | _ => false

end Ghost.CoinRecovery.Fixtures

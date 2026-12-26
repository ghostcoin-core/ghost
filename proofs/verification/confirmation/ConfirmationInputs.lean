import FullHeader
import ObservedConfirmation

namespace Ghost.Confirmation.Fixture

-- Five families in the compiled driver. The change index selects an
-- input variation. Model bytes by equality tokens and their observed fields.
def purpose (family change : Nat) := if change = 28 then 3 else family

def kind (family change : Nat) :=
  if change = 47 then 83 else if family = 0 then 80 else if family ≤ 2 then 81 else 82

def width (family change : Nat) :=
  (if family = 0 then 1638987 else if family ≤ 2 then 1638747 else 448) -
    if change = 25 then 1 else 0

def approved (family change : Nat) : Blob := ⟨77,width family change,kind family change⟩

def testBody (family slot change : Nat) : Body :=
  let tx := approved family change
  let captured := if change = 2 then { tx with size := 0 }
    else if change = 7 then { tx with token := 76 } else tx
  let txs := (List.range 3).map fun i =>
    if i == slot || (change == 8 && i == (slot+1)%3) then captured else ⟨20,2,82⟩
  let outcome : Blob := ⟨90,if change = 3 then 0 else if change = 18 then 1025 else 800,
    if change = 11 then 84 else tx.kind⟩
  let receipts := (List.range 3).map fun i =>
    if i = (if change = 9 then (slot+1)%3 else slot) then outcome else ⟨91,265,82⟩
  if change = 51 then ⟨[],[]⟩
  else ⟨txs,if change = 1 then receipts.dropLast else receipts⟩

-- Only used to distinguish the small ordered lists in the fixtures.
def operationsCodec : Codec := ⟨Blob.token,fun rows => rows.foldl (fun n row => n*100+row.token) 1⟩

def checkedHeader (b : Body) (change : Nat) : Header :=
  let a := operationsCodec.root b.txs + (if change = 5 ∨ change = 39 then 1 else 0)
  let r := operationsCodec.root b.receipts + (if change = 6 ∨ change = 39 then 1 else 0)
  ⟨if change = 4 then none else some (a,r)⟩

def view (header : Header) (change : Nat) : View :=
  if change = 32 then ⟨1,11,7,6,[header,header],[41,42],some 40⟩
  else ⟨if change = 30 ∨ change = 31 then 2 else 1,if change = 31 then 12 else 11,7,5,
        [header,header,header],[40,41,42],none⟩

def branch (header : Header) (change : Nat) : FullView :=
  let held := fun block => if change = 36 ∨ block ≠ 40 then none else some header
  if change = 35 then ⟨5,[40],held⟩
  else ⟨0,[if change = 34 then 90 else 11,14,15,16,17,if change = 33 then 90 else 40],held⟩

def account (family change : Nat) : AccountTx :=
  let coin := family = 3
  let destination := if change = 49 then Tree.other else if coin then .coin else .data
  let value := if coin then (if change = 46 then 0 else 50)
               else if change = 46 then 249999999999999999 else 250000000000000000
  ⟨7,destination,value,if change = 25 then 445 else 446,if change = 24 then 2 else 3,20,67,31,3⟩

def signature (family change : Nat) (blob : Blob) (id genesis : Nat) : Option Signed :=
  let tx := account family change
  let signed := if change = 43 then {tx with otherFields := 4} else tx
  if change = 44 ∨ blob.token ≠ 77 ∨ id ≠ 7 ∨ genesis ≠ 11 then none
  else some ⟨signed,if change = 41 then 4 else 3,if change = 42 then 2 else 1,
             if change = 45 then 22 else 77⟩

def envelope (family change : Nat) : Fields :=
  let coin := family = 0
  let current := if coin then 2 else 1
  let zeroHigh := decide (coin ∨ change ≠ 26)
  let party := if coin ∧ change = 26 then 70 else 71
  let amount := if coin then 9 else 0
  ⟨if change = 24 then 9 else current,if change = 29 then 6 else 7,17,
   if coin then 51 else purpose family change,zeroHigh,party,if change = 27 then amount+1 else amount,67⟩

def leaf (family : Nat) := if family = 4 then 53 else if family = 3 then 52 else 51

def content (family change : Nat) : Payload :=
  if change = 19 then .other
  else if family = 0 then
    .remainder ⟨16909060,84281096,if change = 21 then 50 else 51,if change = 22 then 66 else 67,none⟩
      71 9 472
  else if family ≤ 2 then
    .decision (if change = 21 then 0 else purpose family change) (if change = 22 then 70 else 71)
  else
    let amount := if family = 3 then some (if change = 21 then 51 else (account family change).value) else none
    let altered := change = 22 ∨ (change = 21 ∧ family = 4)
    .stored ⟨16909060,84281096,if change = 20 then 55 else leaf family,if altered then 66 else 67,
             some (if change = 26 then 30 else 31)⟩ amount

def parse (family change : Nat) (_ : Nat) (blob : Blob) : Option Receipt :=
  if blob.token ≠ 90 then some ⟨true,[]⟩
  else if change = 17 then none
  else
    let account := if change = 13 then Tree.other
      else if family = 0 ∨ family = 3 then .coin else .data
    let code := if change = 14 then 99
      else if family = 0 then 1 else if family ≤ 2 then 2 else if family = 3 then 3 else 4
    let marker := if change = 20 then 16 else 17
    let topics := [code] ++ (if family < 3 then [marker] else []) ++ (if change = 16 then [0] else [])
    let logs := if change = 12 then [] else
      [Log.mk account topics (content family change)] ++
      (if change = 15 then [⟨.other,[],.other⟩] else [])
    some ⟨change != 10,logs⟩

def ops (family change : Nat) : Operations :=
  ⟨operationsCodec,⟨parse family change,fun _ => envelope family change,⟨1,2,3,4⟩⟩,
    signature family change,fun _ _ => 52,fun _ => 53⟩

def code : Issue → Nat
  | .network => 1
  | .block => 2
  | .body => 3
  | .transactions => 4
  | .receipts => 5
  | .transaction => 6
  | .funding => 7
  | .receipt => 8
  | .effect => 9

def trial (family slot change : Nat) : List Nat :=
  let o := ops family change
  let b := testBody family slot change
  let header := checkedHeader b change
  let selected := view header change
  let h := if change = 38 then 0 else 5
  let sent := approved family change
  let request : Request := ⟨11,account family change,3,1⟩
  let short := if family ≥ 3 then
      thenCheck (funded o request selected h (o.codec.digest sent) b) (fun pair => .ok pair.1)
    else pending o (track o.codec (view header 0) sent) selected h b
  let intent : Action := ⟨7,11,o.codec.digest sent,if change = 37 then 42 else leaf family⟩
  let full := coinAction o intent (branch header change) h 40 b
  let sampled := match short with
    | .ok inc => [0,inc.index+1]
    | .failed e => [code e,0]
  sampled ++ [match full with | .ok _ => 0 | .failed e => code e]

def check : List Nat → Bool
  | family :: slot :: change :: expected => trial family slot change == expected
  | _ => false

end Ghost.Confirmation.Fixture

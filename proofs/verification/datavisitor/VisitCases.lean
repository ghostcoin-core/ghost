import VisitOpenings
import DataFixtures
import ReadFixtures

namespace Ghost.DataVisitor
open HeaderParse DataRecovery Recovery

-- The fixture adapter uses repeated bytes for its opaque identifiers.
def rep (x : UInt8) := List.replicate 32 x
def num (x : UInt8) := integer (rep x)
def mock (r : ReceiptRead.Appended) : Decode :=
  let n := code r.note
  if n = 10 then .foreign else if n = 11 then .malformed else
  let fp := r.note[1]?.getD 0
  let salt := integer (List.replicate 16 (if n = 13 then 9 else 8))
  let d : Note := ⟨true,if n = 12 then 1 else 0,0,true,salt,(r.note[2]?.getD 0).toNat⟩
  .opened ⟨d,num fp,if fp = 17 then 0 else num fp⟩

def fixture : Inputs :=
  ⟨ReceiptRead.dataAccount,rep 81,rep 82,rep 0,mock,fun _ => [1]⟩

def callbacks (stop : Bool) : List Callback → Nat × List Callback
  | [] => (0,[])
  | .bad::_ => (2,[])
  | .append r::rest =>
    if stop then (4,[.append r]) else
    let next := callbacks stop rest
    (next.1,.append r :: next.2)
  | .spend m p::rest =>
    let next := callbacks stop rest
    (next.1,.spend m p :: next.2)

def observe (matchesRoot stop : Bool) (raws : List Bytes) :=
  if !matchesRoot then (1,([] : List Callback)) else
  callbacks stop (raws.flatMap fun raw =>
    let t := trace fixture raw
    t.calls.map (callback fixture) ++ (if t.stop = .done then [] else [.bad]))

-- Enumerate only the ten possible fixture marker names. The general
-- theorems use an arbitrary deterministic predecessor observation.
def priorMarker : Predecessor := fun pos m =>
  (((List.range 10).reverse.map (fun k => num (UInt8.ofNat k))).find?
    (fun k => decide (k < m) && (pos k).isSome)).getD 0

def fixtureBlock (fork : Bool) (h edit : Nat) (rs : List Bytes) : InputBlock :=
  ⟨⟨h,hashAt fork h⟩,hashAt fork (h-1),true,if edit = 1 then [0] else [1],rs,
   some (if edit = 5 then 238 else h,if edit = 6 then 239 else 100+h),(h,100+h)⟩

def blocks (fork : Bool) (h fault : Nat) : List (List Bytes) → List InputBlock
  | [] => []
  | r::rs =>
    fixtureBlock fork h (if rs.isEmpty then fault else 0) r :: blocks fork (h+1) fault rs

def recovered (row : Record) : List Nat :=
  let spent := match row.stored.status with
    | .spent i => i
    | .unspent => 0
  [row.item.commitment%256,row.item.marker%256,row.item.length,row.item.position,
   spent,row.stored.purpose.getD 0]

def summarize (result : DataRecovery.Result) :=
  let kept := result.saved
  [errorCode result.error,result.rows.length] ++ result.rows.flatMap recovered ++
    [kept.boundary.height,kept.scan.count,kept.scan.items.length,kept.index.markers.length] ++
    ((kept.index.markers.zip kept.index.purposes).flatMap fun (m,p) => [m%256,p])

def start (first : List Bytes) :=
  (step priorMarker (plan false 1 0 3) base (project fixture (fixtureBlock false 1 0 first))).state

def observeRecovery (first : Option (List Bytes)) (target fault : Nat) (receipts : List (List Bytes)) :=
  let old := (first.map start).getD base
  let fork := first.isSome
  let q := plan fork target fault (receipts.length + old.boundary.height)
  summarize (restore fixture priorMarker 1 q old (blocks fork (old.boundary.height+1) fault receipts))

end Ghost.DataVisitor

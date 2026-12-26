import WireReplay
import CoinFixtures

namespace Ghost.CoinVisitor
open CoinRecovery
open HeaderParse (Bytes)

namespace Fixture

abbrev Batches := List (List Bytes)

def word (n : UInt8) := List.replicate 31 0 ++ [n]

-- Only the first four bytes encode supplied test decisions. The note
-- padding, commit amount, salt, position and marker are parsed elsewhere.
def observation (legacy : Bool) (note : Bytes) : Reading :=
  match note with
  | label :: number :: amount :: rule :: _ =>
    let n := number.toNat
    let made := if legacy && rule != 0 then none else some (n,n % 100)
    let value := Contents.mk n amount.toNat (label != 3) 1 made
    if legacy then
      match label.toNat with
      | 2 | 4 | 6 => .opened value
      | 1 | 5 => .malformed
      | _ => .unrelated
    else
      match label.toNat with
      | 0 | 4 | 5 | 6 => .unrelated
      | 2 => .malformed
      | _ => .opened value
  | _ => .malformed

def inputs : Inputs :=
  ⟨[103,104,111,115,116] ++ List.replicate 14 0 ++ [1],⟨word 11,word 12,word 13⟩,
    fun _ => [1],fun a => observation false a.note,fun _ => observation true⟩

-- The Rust driver interns the actual ordered byte slices for each root.
-- Here only the result of equality against the header token is needed.
def block (fork : Bool) (index fault h : Nat) (raw : List Bytes) : InputBlock :=
  let issue := if index = h then fault else 0
  { atBlock := ⟨h,Fixtures.blockHash fork h⟩
    parent := Fixtures.blockHash fork (h-1)
    root := h
    receiptRoot := if issue = 3 then [0] else [1]
    raw := raw
    header := issue != 1, recovered := issue != 2
    coinOK := issue != 4, markerOK := issue != 5 }

def trial (fork : Bool) (s : Session) (index fault : Nat) (raw : Batches) :=
  let start := if fork then 2 else 0
  let bs := raw.zipIdx.map fun (rows,i) => block fork index fault (start+i+1) rows
  restore inputs s (Fixtures.selected fork (start + bs.length) index fault) bs

def firstScan (raw : Batches) := (trial false Fixtures.first 0 0 raw).1

def scan (index fault : Nat) (raw : Batches) :=
  Fixtures.encoding raw.length (trial false Fixtures.first index fault raw).2

def update (index fault : Nat) (raw : Batches) :=
  let result := trial true Fixtures.prior index fault raw
  (Fixtures.encoding raw.length result.2,Fixtures.snapshot result.1)

end Fixture
end Ghost.CoinVisitor

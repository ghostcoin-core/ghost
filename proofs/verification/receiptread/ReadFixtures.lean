import ReadBlock

namespace Ghost.ReceiptRead
open HeaderParse

def coinAccount : Bytes := [103,104,111,115,116] ++ List.replicate 14 0 ++ [1]
def dataAccount : Bytes := [103,104,111,115,116] ++ List.replicate 14 0 ++ [2]
def knownTags : Tags := ⟨List.replicate 32 11,List.replicate 32 12,List.replicate 32 13⟩

def observe (a : Bytes) (refuse : Option Nat) (raw : Bytes) :=
  let t := readReceipt a (fun v => decide (refuse ≠ some v.index)) raw
  (t.stop, if t.stop = .done then some t.cursor else none, t.calls)

def observedBlock (correct : Bool) (receipts : List Bytes) :=
  checkBlock id (fun _ => [1]) (if correct then [1] else [0]) coinAccount knownTags receipts

end Ghost.ReceiptRead

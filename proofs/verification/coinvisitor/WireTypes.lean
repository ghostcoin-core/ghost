import ReadBlock
import PayOrigin

namespace Ghost.CoinVisitor
open HeaderParse CoinRecovery Recovery
open ReceiptRead (Appended Tags)

-- The parser fixes the byte layout. The root and the two opening results
-- belong to one supplied chain and owner context throughout a refresh.
structure Inputs where
  account : Bytes
  tags : Tags
  root : List Bytes → Bytes
  current : Appended → Reading
  legacy : Appended → Bytes → Reading

structure InputBlock where
  atBlock : Boundary
  parent : Nat
  root : Nat
  receiptRoot : Bytes
  raw : List Bytes
  header : Bool := true
  recovered : Bool := true
  coinOK : Bool := true
  markerOK : Bool := true

def recoveredRows (o : Inputs) (b : InputBlock) :=
  ReceiptRead.checkBlock id o.root b.receiptRoot o.account o.tags b.raw

-- The ordinal of the receipt is retained even if equal byte strings occur
-- more than once. A log index counts unrelated accounts too.
def Origin (o : Inputs) (b : InputBlock) (j i : Nat) (l : ReceiptRead.Log) :=
  ∃ raw h rows, b.raw[j]? = some raw ∧ ReceiptRead.WellFormed raw h ∧
    ReceiptRead.Prefix h.logs rows [] ∧ rows[i]? = some l ∧
    l.address = o.account ∧ h.success = true

def Emitted (o : Inputs) (b : InputBlock) (r : ReceiptRead.Record) :=
  ∃ j i l mode, Origin o b j i l ∧ ReceiptRead.Recognized o.tags l.topics l.data.length mode ∧
    ReceiptRead.decode mode l.topics l.data = r

end Ghost.CoinVisitor

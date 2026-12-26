import ReadRecords
import DataSpends

namespace Ghost.DataVisitor
open HeaderParse DataRecovery Recovery

structure Inputs where
  account : Bytes
  commitTag : Bytes
  spendTag : Bytes
  emptyLeaf : Bytes
  openNote : ReceiptRead.Appended → Decode
  receiptRoot : List Bytes → Bytes

-- A callback retains the complete bytes of the appended record or
-- spent marker. Projection to a recovery event occurs separately.
inductive Callback where
  | append (row : ReceiptRead.Appended)
  | spend (marker : Bytes) (purpose : Nat)
  | bad
  deriving DecidableEq

def entry (o : Inputs) (r : ReceiptRead.Appended) : Entry :=
  ⟨r.tree,r.position,⟨r.salt.map integer,integer r.leaf⟩,r.leaf != o.emptyLeaf,o.openNote r⟩

def toEvent (o : Inputs) : Callback → Event
  | .append r => .append (entry o r)
  | .spend m p => .spend (integer m) p
  | .bad => .bad

def code (bs : Bytes) := (bs.headD 0).toNat

end Ghost.DataVisitor

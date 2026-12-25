import BlockGasImport

namespace Ghost.BlockGas

structure PoolRow where
  limit : Nat
  amount : Nat
  back : Nat
  ok : Bool
  left : Nat
  used : Nat
deriving DecidableEq, Repr

structure ReceiptRow where
  kind : Nat
  amount : Nat
  prior : Nat
  receipt : Receipt
deriving DecidableEq, Repr

def poolAgrees (r : PoolRow) : Bool :=
  let x : Input := ⟨{kind := 0x52}, r.amount, r.back, false⟩
  match step ⟨r.limit,0⟩ x with
  | .refuse => !r.ok && r.limit == r.left && r.used == 0
  | .overflow => false
  | .ok m receipt => r.ok && r.left == m.pool && r.used == m.used &&
    receipt.gas == m.used && receipt.total == m.used

def receiptAgrees (r : ReceiptRow) : Bool :=
  let x : Input := {tx := {kind := r.kind}, limit := r.amount}
  step ⟨r.amount,r.prior⟩ x == .ok ⟨0,r.receipt.total⟩ r.receipt

def account : Input := ⟨{kind := 0x52, receipt := 13}, 48, 25, true⟩
def privateTx : Input := {tx := {kind := 0x50,receipt := 15}, limit := 12}
def rootTx : Input := {tx := {kind := 0x56,receipt := 14}, limit := 0}
def binding : Input := ⟨{kind := 0x57, receipt := 16}, 15, 6, false⟩
def sample : List Input := [account,rootTx,privateTx,binding]

end Ghost.BlockGas

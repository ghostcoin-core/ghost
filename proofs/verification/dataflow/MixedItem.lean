import FileReserve

namespace Ghost.DataFlow

open Ghost.Opening (Holder nodeReserve gasData price)
open Ghost.GasFees (Offer Usage)
open Ghost.PrivateSettlement (Job Row Snapshot Withdrawal)
open Ghost.NoteStock (Book Change)

structure Close where
  label : Nat
  marker : Nat
  purpose : Nat
  verifier : Holder
  fee : Nat
  reference : Nat
  deriving DecidableEq, Repr

def Close.burn (c : Close) (base : Nat) := gasData * max base (price c.reference)
def Close.tip (c : Close) (base : Nat) := c.fee - c.burn base
def Close.forfeit (c : Close) := nodeReserve - c.fee

inductive Item where
  | coin (j : Job)
  | store (payer : Holder) (nonce label : Nat) (offer : Offer) (usage : Usage)
  | close (c : Close)
  deriving DecidableEq, Repr

-- The cash side of a data deposit is the same prepaid frame as a coin
-- deposit. Only a coin job can change the coin inventory.
def Item.cash : Item → Job
  | .coin j => j
  | .store a n i o u => .commit a n i o u
  | .close _ => .quiet

def Item.coinMove : Item → Change
  | .coin j => PrivateSettlement.delta j
  | _ => .idle

def Item.fileMove : Item → Move
  | .store _ _ i _ _ => .add i
  | .close c => .consume c.label c.marker
  | _ => .skip

def Item.gas : Item → Nat
  | .close _ => gasData
  | a => PrivateSettlement.cost a.cash

def Item.fee : Item → Nat
  | .close c => c.fee
  | a => PrivateSettlement.paid a.cash

def burn (base : Nat) : Item → Nat
  | .close c => c.burn base
  | a => PrivateSettlement.loss base a.cash

def tip (base : Nat) : Item → Nat
  | .close c => c.tip base
  | a => PrivateSettlement.gratuity base a.cash

def Item.forfeit : Item → Nat
  | .close c => c.forfeit
  | _ => 0

structure Block where
  miner : Holder
  base : Nat
  limit : Nat
  items : List Item
  deriving DecidableEq, Repr

structure Ledger where
  coin : Snapshot
  files : Book

def initial (p : Quote.Parent) : Ledger := ⟨PrivateSettlement.initial p, NoteStock.empty⟩

def row (r : Block) (room : Nat) (a : Item) : Row := ⟨r.miner,r.base,room,a.cash⟩

def fits (xs : List Holder) (q : Ledger) (r : Block) :=
  r.miner ∈ xs ∧ q.coin.bases.length < 2^64 ∧ Quote.safeHeader q.coin.parent ∧
    r.base = Quote.nextBase q.coin.parent

instance (xs : List Holder) (q : Ledger) (r : Block) : Decidable (fits xs q r) := by
  unfold fits
  infer_instance

def permitted (q : Ledger) (r : Block) (room : Nat) (c : Close) :=
  (c.purpose = 1 ∨ c.purpose = 2) ∧ gasData ≤ room ∧
  PrivateSettlement.belongs (PrivateSettlement.current q.coin (row r room (.close c)))
    q.coin.bases.length c.reference ∧
  c.fee = Quote.pageFee c.reference gasData ∧ c.burn r.base ≤ c.fee ∧ c.fee ≤ nodeReserve

instance (q : Ledger) (r : Block) (room : Nat) (c : Close) :
    Decidable (permitted q r room c) := by
  unfold permitted
  infer_instance

-- Restrict spends to inputs issued before the block. Root membership,
-- envelope shape and verifier acceptance remain supplied observations.
def shape (parent q : Ledger) (r : Block) (room : Nat) : Item → Prop
  | .coin .quiet => False
  | .coin (.commit ..) => True
  | .coin (.reveal w) => w.input ∈ parent.coin.book.issued
  | .store _ _ _ o _ => o.value = nodeReserve
  | .close c => c.label ∈ parent.files.issued ∧ permitted q r room c

instance (parent q : Ledger) (r : Block) (room : Nat) (a : Item) :
    Decidable (shape parent q r room a) := by
  cases a with
  | coin j => cases j <;> simp only [shape] <;> infer_instance
  | _ => simp only [shape] <;> infer_instance

def admits (xs : List Holder) (parent q : Ledger) (r : Block) (room : Nat) (a : Item) :=
  shape parent q r room a ∧
    PrivateSettlement.admissible xs q.coin (row r room a) a.cash

instance (xs : List Holder) (parent q : Ledger) (r : Block) (room : Nat) (a : Item) :
    Decidable (admits xs parent q r room a) := by
  unfold admits
  infer_instance

end Ghost.DataFlow

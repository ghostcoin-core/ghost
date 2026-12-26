import NoteSeries
import Agreement
import ValueReadback
import ValueSupport

namespace Ghost.PrivateSettlement

open Ghost.Opening (Holder gasCoin price)
open Ghost.Supply (State privateDeposit payMiner genesis testBalances)
open Ghost.GasFees (Offer Usage gate reserve settle charged burned net reward)
open Ghost.ValueFlow (Op metered nodeCoinOut payout)
open Ghost.NoteStock (Note Book Change)

structure Withdrawal where
  input : Nat
  marker : Nat
  change : Note
  to : Holder
  out : Nat
  fee : Nat
  reference : Nat
  deriving DecidableEq, Repr

def Withdrawal.burn (w : Withdrawal) (base : Nat) :=
  gasCoin * max base (price w.reference)

def Withdrawal.tip (w : Withdrawal) (base : Nat) := w.fee - w.burn base

def Withdrawal.changeOp (w : Withdrawal) : Change :=
  .spend w.input w.marker w.out w.fee w.change

inductive Job where
  | quiet
  | commit (payer : Holder) (nonce label : Nat) (offer : Offer) (usage : Usage)
  | reveal (w : Withdrawal)
  deriving DecidableEq, Repr

structure Row where
  miner : Holder
  base : Nat
  limit : Nat
  job : Job
  deriving DecidableEq, Repr

def delta : Job → Change
  | .quiet => .idle
  | .commit _ _ label o _ => .add ⟨label, o.value⟩
  | .reveal w => w.changeOp

def cost : Job → Nat
  | .quiet => 0
  | .commit _ _ _ o u => charged o u
  | .reveal _ => gasCoin

def loss (base : Nat) : Job → Nat
  | .quiet => 0
  | .commit _ _ _ o u => burned o u
  | .reveal w => w.burn base

def gratuity (base : Nat) : Job → Nat
  | .quiet => 0
  | .commit _ _ _ o u => reward o u
  | .reveal w => w.tip base

def paid : Job → Nat
  | .quiet => 0
  | .commit _ _ _ o u => net o u
  | .reveal w => w.fee

def writes (miner : Holder) (base : Nat) : Job → List Op
  | .quiet => []
  | .commit payer _ _ o u =>
      metered payer miner o u (ValueFlow.deposit true payer o.value)
  | .reveal w => nodeCoinOut w.to miner w.out w.fee (w.tip base)

def applyJob (miner : Holder) (base : Nat) (s : State) : Job → State
  | .quiet => s
  | .commit payer _ _ o u =>
      settle (privateDeposit (reserve s payer o) payer o.value) payer miner o u
  | .reveal w => payout s w.to miner w.out w.fee (w.tip base) (w.burn base)

def nextNonce (nonces : Holder → Nat) : Job → Holder → Nat
  | .commit payer _ _ _ _ => fun x => if x = payer then nonces x + 1 else nonces x
  | _ => nonces

structure Snapshot where
  state : State
  book : Book
  nonces : Holder → Nat
  parent : Quote.Parent
  bases : List Nat

def initial (parent : Quote.Parent) : Snapshot :=
  ⟨genesis testBalances, NoteStock.empty, fun _ => 0, parent, [parent.base]⟩

-- The list before a row contains the genesis and all earlier base fees.
def current (q : Snapshot) (r : Row) : Nat → Nat :=
  fun i => (q.bases ++ [r.base])[i]?.getD 0

def belongs (refs : Nat → Nat) (height ref : Nat) :=
  ref = refs (Quote.start height) ∨
    (Quote.start height / 4 ≠ 0 ∧ ref = refs (Quote.previous height))

instance (refs : Nat → Nat) (h ref : Nat) : Decidable (belongs refs h ref) := by
  unfold belongs
  infer_instance

def admissible (xs : List Holder) (q : Snapshot) (r : Row) : Job → Prop
  | .quiet => True
  | .commit payer nonce _ o u =>
      payer ∈ xs ∧ nonce = q.nonces payer ∧ nonce + 1 < 2^64 ∧
      o.base = r.base ∧ gate o (q.state.accounts payer) r.limit = .ok ∧
      u.left ≤ o.limit ∧ o.value ≤ (reserve q.state payer o).accounts payer ∧
      q.state.pool.incoming + o.value < 2^256 ∧ 0 < o.value ∧ o.value < 2^96
  | .reveal w =>
      w.to ∈ xs ∧ gasCoin ≤ r.limit ∧
      belongs (current q r) q.bases.length w.reference ∧
      w.fee = Quote.pageFee w.reference gasCoin ∧ w.burn r.base ≤ w.fee

instance (xs : List Holder) (q : Snapshot) (r : Row) (j : Job) :
    Decidable (admissible xs q r j) := by
  cases j <;> simp only [admissible] <;> infer_instance

def permits (xs : List Holder) (q : Snapshot) (r : Row) :=
  r.miner ∈ xs ∧ q.bases.length < 2^64 ∧ Quote.safeHeader q.parent ∧
  r.base = Quote.nextBase q.parent ∧ admissible xs q r r.job

instance (xs : List Holder) (q : Snapshot) (r : Row) : Decidable (permits xs q r) := by
  unfold permits
  infer_instance

def post (q : Snapshot) (r : Row) (book : Book) : Snapshot :=
  ⟨payMiner (applyJob r.miner r.base q.state r.job) r.miner
      (Emission.implementation .fast q.bases.length),
    book, nextNonce q.nonces r.job, ⟨r.limit, cost r.job, r.base⟩, q.bases ++ [r.base]⟩

def step (xs : List Holder) (q : Snapshot) (r : Row) : Option Snapshot :=
  if permits xs q r then (NoteStock.edit q.book (delta r.job)).map (post q r)
  else none

def execute (xs : List Holder) : Snapshot → List Row → Option Snapshot
  | q, [] => some q
  | q, r :: rs => (step xs q r).bind fun u => execute xs u rs

end Ghost.PrivateSettlement

import BindingSample

namespace Ghost.BindingFlow.Sample

open Ghost.Opening (Holder Wallets credit)
open Ghost.Supply (State)
open Ghost.BlockSettlement (applyRows applyOne gates cost Transfer)

-- Saving the finite read set between steps avoids repeated evaluations
-- through earlier wallet functions. Other entries still use the original.
structure Saved where
  previous : State
  values : List (Holder × Nat)

def save (keys : List Holder) (s : State) : Saved :=
  ⟨s,keys.map fun k => (k,s.accounts k)⟩

def read (values : List (Holder × Nat)) (accounts : Wallets) (q : Holder) : Nat :=
  match values with
  | [] => accounts q
  | (k,v) :: rest => if q = k then v else read rest accounts q

def restore (c : Saved) : State :=
  {c.previous with accounts := read c.values c.previous.accounts}

theorem savedRead (keys : List Holder) (s : State) (q : Holder) :
    read (save keys s).values s.accounts q = s.accounts q := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    by_cases eq : q = k
    · subst k
      simp [read,save]
    · simp [read,save,eq] at ih ⊢
      exact ih

theorem restored (keys : List Holder) (s : State) : restore (save keys s) = s := by
  have eq : read (save keys s).values s.accounts = s.accounts := funext (savedRead keys s)
  unfold restore
  rw [show (save keys s).previous = s from rfl,eq]

-- Evaluate each changed account before stepping to the next row. The
-- complete state is retained even on a rejected trace, but remains
-- unobservable to the admission rule whenever its bit is false.
def replay (keys : List Holder) (miner : Holder) (base : Nat) :
    Saved → Nat → List Transfer → Bool × State
  | c, _, [] => (true, restore c)
  | c, pool, r :: rs =>
    let s := restore c
    let here := decide (r.payer ∈ keys) && decide (r.to ∈ keys) && decide (r.offer.base = base) &&
      decide (GasFees.gate r.offer (s.accounts r.payer) pool = .ok) &&
      decide (r.usage.left ≤ r.offer.limit)
    let rest := replay keys miner base (save keys (applyOne miner s r)) (pool - cost r) rs
    (here && rest.1,rest.2)

theorem replayExact (keys : List Holder) (miner : Holder) (base : Nat)
    (s : State) (pool : Nat) (rs : List Transfer) :
    replay keys miner base (save keys s) pool rs =
      (gates keys miner base s pool rs,applyRows miner s rs) := by
  induction rs generalizing s pool with
  | nil => simp [replay,gates,applyRows,restored]
  | cons r rs ih => simp only [replay,restored,ih,gates,applyRows,List.foldl_cons]

def readback (x : Observation) : Bool :=
  let result := replay (keys x) x.miner x.base (save (keys x) (initial x)) x.limit
    (rows x.base (entries x))
  let value := credit result.2.accounts x.miner x.reward
  let nonce := finalNonces (nonces x) (entries x)
  let after := x.before.map fun a => {a with amount := value a.address, nonce := nonce a.address}
  let pass := decide (keys x |>.Nodup) && decide (x.miner ∈ keys x) &&
    decide (Supply.stock (keys x) (initial x) + x.reward < 2^256) && result.1
  pass && decide (x.limit = 30000000) &&
    decide (x.used = due (entries x)) &&
    decide (x.receipts = receiptRows x) && decide (x.after = after)

def compareRows (x : Observation) := permitted x && readback x

theorem compareExact (x : Observation) : compareRows x = matchesRows x := by
  unfold compareRows readback
  rw [replayExact]
  simp only [Bool.and_assoc,matchesRows,funds]
  rfl

theorem checked {x : Observation} (ok : compareRows x = true) : Agrees x :=
  agreement ((compareExact x).symm.trans ok)

#print axioms savedRead
#print axioms restored
#print axioms replayExact
#print axioms compareExact
#print axioms checked

end Ghost.BindingFlow.Sample

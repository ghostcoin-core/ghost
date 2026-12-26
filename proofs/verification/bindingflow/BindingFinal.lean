import BindingReceipts

namespace Ghost.BindingFlow
open Ghost.Opening (Holder credit totalOf)
open Ghost.Supply (State)
open Ghost.Registry (Verifier Root)

def paid (miner : Holder) (s : State) (base reward : Nat) (rs : List Row) :=
  credit (balances miner s base rs).accounts miner reward

variable {digest : Hash} {verify : Verifier} {network : Nat} {rescue : Bool}
    {root : Root} {n : Nonces} {rs : List Row}
    {keys : List Holder} {miner : Holder} {s : State} {base pool : Nat}

theorem lastGas : 713 * 42024 + 36888 = 30000000 ∧ 30000000 < 714 * 42024 := by decide

theorem lastReservation :
    GasFees.gate ⟨42024,1,0,1,0⟩ 42024 (30000000 - 712 * 42024) = .ok ∧
    GasFees.gate ⟨42024,1,0,1,0⟩ 42024 (30000000 - 713 * 42024) = .blockGas ∧
    GasFees.gate ⟨80000,1,0,1,0⟩ 80000 (30000000 - 712 * 42024) = .blockGas := by decide

theorem mixedCapacity (rs : List Row) :
    due rs ≤ 30000000 ↔ rs.length * 42024 + rescueCount rs * 512 ≤ 30000000 := by
  simp [due,Nat.mul_comm]

variable (ok : Admitted digest verify network rescue root n rs)
    (funds : Funded keys miner s base pool rs)
include ok funds

theorem finalBalances (reward : Nat) :
    totalOf (paid miner s base reward rs) keys + due rs * base =
      totalOf s.accounts keys + reward := by
  have h := conservation ok funds
  rw [paid,Opening.sumCredit funds.safe.distinct funds.producer]
  omega

theorem noOverflow (reward : Nat) (room : totalOf s.accounts keys + reward < 2^256)
    (who : Holder) (seen : who ∈ keys) : paid miner s base reward rs who < 2^256 := by
  have eq := finalBalances ok funds reward
  have le := Opening.amountWithin funds.safe.distinct seen (paid miner s base reward rs)
  omega

theorem atLimit (size : rs.length = 713) (blockLimit : pool = 30000000) :
    rescueCount rs ≤ 72 ∧ pool - due rs = 36888 - 512 * rescueCount rs ∧
    pool - due rs < 42024 := by
  have h := fits ok funds
  unfold due at *
  omega

theorem full (size : rs.length = 713) (blockLimit : pool = 30000000) (r : Row)
    (validScheme : Registry.Authorized rescue (payment digest r))
    (room : charge r ≤ r.order.limit) :
    ¬ Funded keys miner s base pool (rs ++ [r]) := by
  intro longer
  have limit := BlockSettlement.consumes longer.charges
  have prior := exactGas ok base rs (fun _ h => h)
  have residual := (atLimit ok funds size blockLimit).2.2
  have charge := (chargeBounds base validScheme room).1
  unfold rows at prior limit
  rw [List.map_append,BlockSettlement.gasAppend,prior] at limit
  change due rs + (BlockSettlement.cost (transfer base r) + 0) ≤ pool at limit
  omega

-- The same successful import fixes the receipt gas, balance loss and
-- nonce deltas. Reward is supplied by block finalization.
theorem settled (labels : Labels) (reward : Nat) {c : Import.Candidate}
    {head : Bool} {out : Processor.Output}
    (same : c.txs = body labels digest root base rs)
    (config : c.settings = ({} : Processor.Block))
    (written : Import.nodeImport c = .write head out) :
    c.gas = due rs ∧ c.gas ≤ pool ∧
    out.receipts = receipts labels base rs ∧ out.logs = [] ∧
    (∀ q, finalNonces n rs q = n q + sent q rs) ∧
    totalOf (paid miner s base reward rs) keys + c.gas * base =
      totalOf s.accounts keys + reward := by
  have gasEq := (commitments labels base ok same config written).1
  rw [gasEq,(forwarded labels base ok same config written).1]
  exact ⟨rfl,fits ok funds,rfl,rfl,finalCount ok.ordered,finalBalances ok funds reward⟩

#print axioms lastGas
#print axioms lastReservation
#print axioms mixedCapacity
#print axioms finalBalances
#print axioms noOverflow
#print axioms atLimit
#print axioms full
#print axioms settled

end Ghost.BindingFlow

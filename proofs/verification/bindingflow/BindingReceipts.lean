import BindingQueue

namespace Ghost.BindingFlow

open Ghost.BlockSettlement (records Record gas cost)
open Ghost.Registry (Verifier Root)
open Ghost.Processor (Tx Output)
open Ghost.Import (Candidate)

def receipts (labels : Labels) (base : Nat) (rs : List Row) :=
  labels.rootReceipt :: (records 0 (rows base rs)).map labels.receipt

def outcome (labels : Labels) (base : Nat) (rs : List Row) : Output :=
  ⟨receipts labels base rs,[],due rs⟩

variable {digest : Hash} {verify : Verifier} {network : Nat} {rescue : Bool}
    {root : Root} {n : Nonces} {rs : List Row}
    (labels : Labels) (base : Nat)

theorem actionFields (digest : Hash) (root : Root) (before : Nat) (a : List Row) :
    let ts := actions labels digest root base before a
    ts.map Tx.receipt = (records before (rows base a)).map labels.receipt ∧
    ts.flatMap Processor.visibleLogs = [] := by
  induction a generalizing before with
  | nil => exact ⟨rfl,rfl⟩
  | cons r a ih =>
    have tail := ih (before + cost (transfer base r))
    simp [actions,action,Processor.visibleLogs,records,rows,tail.1,tail.2]

theorem cumulative (digest : Hash) (root : Root) (a : List Row) (t : Tx) :
    ((t :: actions labels digest root base t.gasAfter a).getLast?.map Tx.gasAfter).getD 0 =
      t.gasAfter + gas (rows base a) := by
  induction a generalizing t with
  | nil => simp [actions,gas,rows]
  | cons r a ih =>
    rw [actions,List.getLast?_cons_cons]
    change _ = t.gasAfter + (cost (transfer base r) + gas (rows base a))
    rw [← Nat.add_assoc]
    exact ih (action labels digest root base t.gasAfter r)

theorem count (rs : List Row) :
    (receipts labels base rs).length = rs.length + 1 := by
  simp [receipts,BlockSettlement.countRecords,rows]

variable (ok : Admitted digest verify network rescue root n rs)
include ok

theorem run :
    let report := Processor.process {} (body labels digest root base rs)
    report.out = outcome labels base rs ∧ report.finalized = 1 ∧
    report.checks = List.range (rs.length+1) ∧ report.contexts = List.range (rs.length+1) := by
  have fields := actionFields labels base digest root 0 rs
  have total := cumulative labels base digest root rs (rootTx labels root)
  change ((body labels digest root base rs).getLast?.map Tx.gasAfter).getD 0 =
    0 + gas (rows base rs) at total
  rw [Nat.zero_add,exactGas ok base rs (fun _ x => x)] at total
  dsimp only
  rw [Processor.successOutput _ _ (processorSuccess labels base ok),length,total]
  simp [outcome,receipts,body,Processor.visibleLogs,rootTx,fields.1,fields.2]

theorem receiptSlot {a b : List Row} {r : Row} (split : rs = a ++ r :: b) :
    (receipts labels base rs)[a.length+1]? =
      some (labels.receipt ⟨true,due a + charge r⟩) := by
  subst rs
  have prior := exactGas ok base a (fun _ h => List.mem_append_left _ h)
  have member : r ∈ a ++ r :: b := by simp
  have eq := exactCharge base (gasRoom ok r member).2
  have pos := BlockSettlement.atIndex 0 (rows base a) (rows base b) (transfer base r)
  rw [Nat.zero_add,prior] at pos
  simp only [rows,List.length_map] at pos
  simp only [receipts,List.getElem?_cons_succ,List.getElem?_map,rows,List.map_append,
    List.map_cons,pos,Option.map_some,BlockSettlement.entry,eq]
  rfl

variable {c : Candidate} {head : Bool} {out : Output}
    (same : c.txs = body labels digest root base rs) (config : c.settings = ({} : Processor.Block))

include same config

theorem forwarded (written : Import.nodeImport c = .write head out) :
    out = outcome labels base rs ∧ c.process.finalized = 1 := by
  have link := (Import.route _ _ _).mp written
  have eq := link.2.2.2.2.2
  have done := run labels base ok
  rw [eq,Import.Candidate.process,same,config]
  exact ⟨done.1,done.2.1⟩

theorem commitments (written : Import.nodeImport c = .write head out) :
    c.gas = due rs ∧ c.receipts = c.rootOf (receipts labels base rs) ∧
    c.bloom = c.bloomOf (receipts labels base rs) ∧ c.stateRoot.1 = c.stateRoot.2 ∧
    out.receipts.length = rs.length + 1 ∧ out.logs = [] := by
  have eq := (forwarded labels base ok same config written).1
  obtain ⟨_,_,gasEq,bloom,rootEq,_,state⟩ := Import.receiptLink _ written
  subst out
  exact ⟨gasEq,rootEq,bloom,state,count labels base rs,rfl⟩

theorem mismatch (bad : c.gas ≠ due rs ∨ c.receipts ≠ c.rootOf (receipts labels base rs) ∨
    c.bloom ≠ c.bloomOf (receipts labels base rs) ∨ c.stateRoot.1 ≠ c.stateRoot.2) :
    ∃ why, Import.nodeImport c = .stop why := by
  apply (Import.noWrite c).mpr
  intro pass
  obtain ⟨_,_,written⟩ := (Import.writeExists c).mpr pass
  obtain ⟨g,r,b,s,_⟩ := commitments labels base ok same config written
  rcases bad with h | h | h | h
  · exact h g
  · exact h r
  · exact h b
  · exact h s

#print axioms actionFields
#print axioms cumulative
#print axioms count
#print axioms run
#print axioms receiptSlot
#print axioms forwarded
#print axioms commitments
#print axioms mismatch

end Ghost.BindingFlow

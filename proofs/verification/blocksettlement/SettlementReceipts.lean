import SettlementAdmission

namespace Ghost.BlockSettlement

open Ghost.Opening (Holder)
open Ghost.Import (Candidate)
open Ghost.Supply (State)

def billed (before : Nat) (rs : List Record) :=
  (rs.getLast?.map Record.cumulative).getD before

theorem finalGas (before : Nat) (rs : List Transfer) :
    billed before (records before rs) = before + gas rs := by
  induction rs generalizing before with
  | nil => simp [billed,gas,records]
  | cons r rs ih =>
    cases rs with
    | nil => simp [billed,entry,records,gas]
    | cons t ts =>
      change billed before _ = before + (cost r + gas (t :: ts))
      rw [← Nat.add_assoc, ← ih]
      simp only [billed,records,List.getLast?_cons_cons]
      rw [List.getLast?_eq_getLast (by simp)]
      rfl

-- Keep the emitted record sequence separate from its opaque encoding.
def output (code : Record → Nat) (rows : List Transfer) : Processor.Output :=
  ⟨(records 0 rows).map code, [], gas rows⟩

theorem expectedOutput (c : Candidate) (code : Record → Nat) (rows : List Transfer)
    (source : c.items = items code rows) : Import.expected c = output code rows := by
  have last := finalGas 0 rows
  simp only [Nat.zero_add,billed] at last
  simp [Import.expected, Import.Candidate.txs, source, items, asItem, output,
    Processor.visibleLogs, Function.comp_def, List.getLast?_map, Option.map_map, last]

variable {c : Candidate} {h : Bool} {code : Record → Nat} {rows : List Transfer}
  {out : Processor.Output}

theorem forwarded (source : c.items = items code rows)
    (ok : Import.nodeImport c = .write h out) :
    out = output code rows ∧ c.process.out = out ∧ c.process.finalized = 1 := by
  obtain ⟨_,_,pass,_,_,rfl⟩ := (Import.route _ _ _).mp ok
  have a := Import.forwarded c pass
  exact ⟨a.1.trans (expectedOutput c code rows source),rfl,a.2.1⟩

theorem commitments (source : c.items = items code rows)
    (ok : Import.nodeImport c = .write h out) :
    c.gas = gas rows ∧ c.receipts = c.rootOf ((records 0 rows).map code) ∧
    c.bloom = c.bloomOf ((records 0 rows).map code) ∧ c.stateRoot.1 = c.stateRoot.2 ∧
    out.receipts.length = rows.length ∧ out.logs = [] := by
  obtain ⟨_,_,gasEq,bloom,root,_,state⟩ := Import.receiptLink c ok
  obtain ⟨rfl,_,_⟩ := forwarded source ok
  exact ⟨gasEq,root,bloom,state,by simp [output,countRecords],rfl⟩

theorem entryOrder (source : c.items = items code rows)
    (ok : Import.nodeImport c = .write h out)
    {a b : List Transfer} {r : Transfer} (split : rows = a ++ r :: b) :
    out.receipts[a.length]? = some (code (entry (gas a) r)) := by
  rw [(forwarded source ok).1,split]
  simp only [output,List.getElem?_map,atIndex,Option.map_some,Nat.zero_add]

theorem chargedGas {keys : List Holder} {miner : Holder} {base pool : Nat} {s : State}
    (source : c.items = items code rows) (ok : Import.nodeImport c = .write h out)
    (valid : allowed keys miner base s pool rows) :
    (applyRows miner s rows).retired = s.retired + c.gas * base ∧ c.gas ≤ pool := by
  rw [totalLoss, feeProduct valid, (commitments source ok).1]
  exact ⟨rfl,consumes valid⟩

theorem mismatch (source : c.items = items code rows)
    (bad : c.gas ≠ gas rows ∨ c.receipts ≠ c.rootOf ((records 0 rows).map code) ∨
      c.bloom ≠ c.bloomOf ((records 0 rows).map code) ∨ c.stateRoot.1 ≠ c.stateRoot.2) :
    ∃ why, Import.nodeImport c = .stop why := by
  apply (Import.noWrite c).mpr
  intro valid
  obtain ⟨_,_,ok⟩ := (Import.writeExists c).mpr valid
  obtain ⟨g,r,b,s,_⟩ := commitments source ok
  rcases bad with a | a | a | a
  · exact a g
  · exact a r
  · exact a b
  · exact a s

#print axioms finalGas
#print axioms expectedOutput
#print axioms forwarded
#print axioms commitments
#print axioms entryOrder
#print axioms chargedGas
#print axioms mismatch

end Ghost.BlockSettlement

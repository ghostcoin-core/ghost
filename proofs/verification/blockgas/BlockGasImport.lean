import BlockGasTrace

namespace Ghost.BlockGas

-- The candidate is checked by the processor and validator. Its observed
-- per-transaction cumulative gas comes from running the meter, starting
-- with the block limit and no gas used. Other handler outputs stay inputs.
def recorded (c : Import.Candidate) (limit : Nat) (xs : List Input) (t : Trace) : Prop :=
  limit < cap ∧ (∀ x ∈ xs, x.ready) ∧ run ⟨limit, 0⟩ xs = some t ∧ c.txs = t.entries

theorem observed (c : Import.Candidate) (limit : Nat) (xs : List Input) (t : Trace)
    (h : recorded c limit xs t) :
    fits ⟨limit,0⟩ xs ∧ t = forecast ⟨limit,0⟩ xs := by
  exact (runIff _ limit xs ⟨rfl, h.1⟩ h.2.1 t).mp h.2.2.1

theorem charged (c : Import.Candidate) (limit : Nat) (xs : List Input) (t : Trace)
    (h : recorded c limit xs t) :
    (Import.expected c).gas = charge xs ∧ t.meter.pool + charge xs = limit ∧
    (t.receipts.map Receipt.gas).sum = charge xs := by
  have ⟨p,eq⟩ := observed c limit xs t h
  have ⟨_,used,pool⟩ := total _ limit xs ⟨rfl, h.1⟩ p
  have stamped := h.2.2.2
  rw [eq] at stamped ⊢
  refine ⟨?_,pool,receiptSum _ _⟩
  change (c.txs.getLast?.map Processor.Tx.gasAfter).getD 0 = _
  rw [stamped, lastGas]
  simpa using used

theorem processorGas (c : Import.Candidate) (limit : Nat) (xs : List Input) (t : Trace)
    (h : recorded c limit xs t) (ok : c.process.failure = none) :
    c.process.out.gas = charge xs ∧ c.process.out.gas ≤ limit ∧
    c.process.out.receipts = xs.map (fun x => x.tx.receipt) := by
  obtain ⟨gas,left,_⟩ := charged c limit xs t h
  rw [(Import.forwarded c ok).1, gas]
  have ids := (entries ⟨limit,0⟩ xs).1
  rw [← (observed c limit xs t h).2, ← h.2.2.2] at ids
  refine ⟨rfl, by omega, ?_⟩
  simpa [Import.expected, Import.Candidate.txs, Function.comp_def] using ids

theorem writtenGas (c : Import.Candidate) (limit : Nat) (xs : List Input) (t : Trace)
    (h : recorded c limit xs t) {head : Bool} {o : Processor.Output}
    (ok : Import.nodeImport c = .write head o) :
    c.gas = (t.receipts.map Receipt.gas).sum ∧ c.gas + t.meter.pool = limit ∧
    c.gas < cap ∧ o.gas = charge xs ∧ o.receipts.length = xs.length := by
  have ⟨_, _, pass, _, _, echo⟩ := (Import.route c _ _).mp ok
  have used := (Import.receiptLink c ok).2.2.1
  obtain ⟨_,left,amount⟩ := charged c limit xs t h
  obtain ⟨gas,_,ids⟩ := processorGas c limit xs t h pass
  have bound := h.1
  rw [echo,gas] at used
  rw [echo,ids,List.length_map]
  exact ⟨used.trans amount.symm, by omega, by omega, gas, rfl⟩

theorem differentTotal (c : Import.Candidate) (limit : Nat) (xs : List Input) (t : Trace)
    (h : recorded c limit xs t) (different : c.gas ≠ charge xs)
    (head : Bool) (o : Processor.Output) : Import.nodeImport c ≠ .write head o := by
  intro ok
  have gas := (writtenGas c limit xs t h ok).1
  exact different (gas.trans (charged c limit xs t h).2.2)

theorem includedAmount (c : Import.Candidate) (limit : Nat) (xs ys : List Input)
    (x : Input) (t : Trace) (h : recorded c limit (xs ++ x :: ys) t) :
    charge xs + (needed x).take ≤ limit ∧
    t.receipts[xs.length]? = some
      ⟨x.tx.kind, (needed x).success, (needed x).net, charge xs + (needed x).net⟩ ∧
    charge xs + (needed x).net < cap := by
  obtain ⟨p,eq⟩ := observed _ _ _ _ h
  rw [eq]
  simpa using everyReceipt ⟨limit,0⟩ limit xs ys x ⟨rfl,h.1⟩ p

end Ghost.BlockGas

#print axioms Ghost.BlockGas.observed
#print axioms Ghost.BlockGas.charged
#print axioms Ghost.BlockGas.processorGas
#print axioms Ghost.BlockGas.writtenGas
#print axioms Ghost.BlockGas.differentTotal
#print axioms Ghost.BlockGas.includedAmount

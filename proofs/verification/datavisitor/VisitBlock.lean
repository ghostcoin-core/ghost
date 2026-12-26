import VisitWire

namespace Ghost.DataVisitor
open HeaderParse DataRecovery Recovery

structure InputBlock where
  atBlock : Boundary
  parent : Nat
  headerOK : Bool
  receiptsRoot : Bytes
  receipts : List Bytes
  expected : Option (Nat × Nat)
  computed : Nat × Nat

def agrees (o : Inputs) (b : InputBlock) :=
  ReceiptRead.rootAgrees (o.receiptRoot b.receipts) b.receiptsRoot

def project (o : Inputs) (b : InputBlock) : Frame :=
  ⟨b.atBlock,b.parent,b.headerOK,agrees o b,stream o b.receipts,b.expected,b.computed⟩

def history (o : Inputs) (bs : List InputBlock) := bs.map (project o)

def restore (o : Inputs) (pred : Predecessor) (network : Nat) (q : Plan) (s : State)
    (bs : List InputBlock) := refresh pred network q s (history o bs)

def checkedVisit (o : Inputs) (b : InputBlock) (h : Nat) (s : Scan) : Batch :=
  if agrees o b then readAll o b.atBlock.height h s b.receipts else (none,[])

theorem rootBeforeCalls {o : Inputs} {b : InputBlock} (mismatch : o.receiptRoot b.receipts ≠ b.receiptsRoot)
    (target : Nat) (s : Scan) : checkedVisit o b target s = (none,[]) := by
  simp [checkedVisit,agrees,ReceiptRead.rootAgrees,mismatch]

theorem visitResult (o : Inputs) (b : InputBlock) (target : Nat) (s : Scan) :
    checkedVisit o b target s =
      if o.receiptRoot b.receipts = b.receiptsRoot then
        readBatch b.atBlock.height target s (project o b).events else (none,[]) := by
  simp [checkedVisit,agrees,ReceiptRead.rootAgrees,project,streamBatch]

-- An unsuccessful receipt or append takes precedence even over a marker
-- refusal recorded by an earlier callback in the same block.
theorem resultOrder {o b pred q s} (linked : link q s (project o b) = none) :
    let callbacks := checkedVisit o b q.height s.scan
    (step pred q s (project o b)).error =
      checkBlock callbacks.1.isSome (insertAll pred s.index callbacks.2).failure b.expected b.computed := by
  dsimp only
  rw [step,linked,checkedVisit]
  rw [streamBatch]
  cases e : agrees o b <;> simp [project,e,checkBlock]

def WellRead (o : Inputs) (b : InputBlock) :=
  o.receiptRoot b.receipts = b.receiptsRoot ∧ Event.bad ∉ stream o b.receipts

theorem oneGood {pred q s f} (ok : (step pred q s f).error = none) :
    f.receiptsOK = true ∧ Event.bad ∉ f.events := by
  obtain ⟨_,root,someScan,_⟩ := acceptedBlock.mp ok
  obtain ⟨_,scanOK⟩ := Option.isSome_iff_exists.mp someScan
  exact ⟨root,validEvents scanOK⟩

theorem replayGood {pred q s fs} (ok : (replay pred q s fs).error = none) :
    ∀ f ∈ fs, f.receiptsOK = true ∧ Event.bad ∉ f.events := by
  induction fs generalizing s with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨head,tail⟩ := replayCons ok
    rw [tail] at ok
    intro x m
    rcases List.mem_cons.mp m with rfl | rest
    · exact oneGood head
    · exact ih ok x rest

variable {o : Inputs} {pred : Predecessor} {q : Plan} {s : State}
  {network : Nat} {bs : List InputBlock}

theorem allGood (ok : (restore o pred network q s bs).error = none) :
    ∀ b ∈ bs, WellRead o b := by
  let fs := history o bs
  change failureOf network q s (runTrial pred q s fs) = none at ok
  obtain ⟨_,first,last,_⟩ := successIff.mp ok
  intro b mem
  have inside : project o b ∈ window q s fs ++ suffix q s fs := by
    rw [window,suffix,List.take_append_drop]
    exact List.mem_map_of_mem mem
  have clear : (project o b).receiptsOK = true ∧ Event.bad ∉ (project o b).events := by
    rcases List.mem_append.mp inside with early | late
    · exact replayGood first _ early
    · exact replayGood last _ late
  simpa [project,WellRead,agrees,ReceiptRead.rootAgrees] using clear

theorem allParsed (ok : (restore o pred network q s bs).error = none) {b : InputBlock}
    (inBlock : b ∈ bs) (raw : Bytes) (here : raw ∈ b.receipts) :
    o.receiptRoot b.receipts = b.receiptsRoot ∧
    ∃ h rows, ReceiptRead.WellFormed raw h ∧ ReceiptRead.Prefix h.logs rows [] ∧
      (trace o raw).calls = ReceiptRead.events o.account h.success 0 rows := by
  obtain ⟨root,good⟩ := allGood ok b inBlock
  exact ⟨root,parseIff.mp ⟨(cleanPacket (cleanStream good raw here)).1,rfl⟩⟩

theorem onError {prior : Spends} (saved : Aligned s.index prior)
    (failure : (restore o pred network q s bs).error = some e) :
    (restore o pred network q s bs).saved = s ∧ (restore o pred network q s bs).rows = [] :=
  failureRetainsEverything saved failure

#print axioms rootBeforeCalls
#print axioms visitResult
#print axioms resultOrder
#print axioms oneGood
#print axioms replayGood
#print axioms allGood
#print axioms allParsed
#print axioms onError

end Ghost.DataVisitor

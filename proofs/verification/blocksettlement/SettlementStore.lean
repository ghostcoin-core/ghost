import SettlementReceipts

namespace Ghost.BlockSettlement

open Ghost.Opening (Holder)
open Ghost.Supply (State)
open Ghost.Choice (Step)
open Ghost.Import (Candidate)

-- step holds the storage, fork choice and publication observations for
-- this candidate. The encoders are observations, never assumed injective.
structure Frame where
  rows : List Transfer
  miner : Holder
  base : Nat
  limit : Nat
  code : Record → Nat
  receiptBytes : List Nat → Nat
  bodyBytes : List Transfer → Nat
  candidate : Candidate
  step : Step

def block (f : Frame) := f.step.store.block

def value (f : Frame) (s : State) :=
  Supply.payMiner (applyRows f.miner s f.rows) f.miner
    (Emission.implementation .fast (block f).height)

def program (f : Frame) :=
  ValueFlow.finish .fast (block f).height f.miner (f.rows.flatMap (writes f.miner))

def receiptValue (f : Frame) :=
  f.receiptBytes ((records 0 f.rows).map f.code)

-- Bind the inputs to the ordinary path. In particular the storage value
-- uses the processor's receipts, not the receipt trie root.
structure Observed (f : Frame) : Prop where
  choice : Choice.Observed f.step
  sameItems : f.candidate.items = items f.code f.rows
  body : (block f).body = f.bodyBytes f.rows
  receipts : (block f).receipts = f.receiptBytes f.candidate.process.out.receipts
  commit : f.step.store.root = f.candidate.stateRoot.2
  active : f.candidate.london = true
  width : f.limit < 2^64

def accepted (f : Frame) :=
  ∃ out, Import.nodeImport f.candidate = .write true out ∧ Choice.stored f.step

def published (f : Frame) (k : Publication.Status) :=
  ∃ r, Import.published f.candidate f.step.pub = some r ∧ r.status = k

variable {f : Frame} {p current : Nat}

theorem acceptedIff (f : Frame) :
    accepted f ↔ Import.accepted f.candidate ∧ f.candidate.setHead = true ∧
      Choice.stored f.step := by
  constructor
  · rintro ⟨out,h,ok⟩
    obtain ⟨a,b,_⟩ := (Import.writeIff _ _ _).mp h
    exact ⟨a,b.symm,ok⟩
  · rintro ⟨a,b,ok⟩
    exact ⟨_,(Import.writeIff _ _ _).mpr ⟨a,b.symm,rfl⟩,ok⟩

theorem direct (seen : Observed f) (parent : f.step.store.parentTD = some p)
    (head : (Choice.race f.step).current = some p)
    (same : (block f).parent = f.step.pub.current) (positive : 0 < (block f).difficulty) :
    published f .canonical ↔ accepted f := by
  rw [acceptedIff]
  exact Choice.extendsHead _ _ seen.choice parent head same positive

theorem selected (seen : Observed f) (parent : f.step.store.parentTD = some p)
    (head : (Choice.race f.step).current = some current) :
    published f .canonical ↔ accepted f ∧
      Choice.wins (Choice.race f.step) current ((block f).difficulty + p) ∧
      Choice.switched f.step := by
  rw [published,Choice.importHead _ _ seen.choice parent head,acceptedIff]
  simp only [and_assoc,block]

theorem side (seen : Observed f) (parent : f.step.store.parentTD = some p)
    (head : (Choice.race f.step).current = some current) :
    published f .side ↔ accepted f ∧
      ¬Choice.wins (Choice.race f.step) current ((block f).difficulty + p) := by
  rw [published,Choice.importSide _ _ seen.choice parent head,acceptedIff]
  simp only [and_assoc,block]

theorem storedFields (seen : Observed f) (ok : accepted f) :
    (block f).receipts = receiptValue f ∧
    f.step.store.root = f.candidate.stateRoot.1 ∧
    f.candidate.roots.readError = false ∧
    ∀ k, f.candidate.roots.remote k = some (f.candidate.roots.actual k) := by
  obtain ⟨out,ho,_⟩ := ok
  have state := (commitments seen.sameItems ho).2.2.2.1
  obtain ⟨actual,eq,_⟩ := forwarded seen.sameItems ho
  rw [seen.receipts,eq,actual,seen.commit,state]
  exact ⟨rfl,rfl,Import.allTrees _ seen.active ho⟩

def read (f : Frame) (kind : Storage.Kind) :=
  f.step.after ⟨kind,some (block f).height,(block f).hash⟩

theorem readAll (seen : Observed f) (ok : accepted f)
    (parent : f.step.store.parentTD = some p) :
    read f .body = some (f.bodyBytes f.rows) ∧
    read f .receipts = some (receiptValue f) ∧ read f .header = some (block f).header ∧
    read f .td = some ((block f).difficulty + p) ∧
    f.step.after ⟨.number,none,(block f).hash⟩ = some (block f).height := by
  have fields := storedFields seen ok
  obtain ⟨_,_,pass⟩ := ok
  have get := Storage.retainedValue f.step.store p parent
    ((Storage.successIff _).mp pass).2.1 seen.choice.unique
    f.step.prior f.step.after seen.choice.reads
  rw [← seen.body, ← fields.1]
  refine ⟨get ⟨_,_⟩ ?_,get ⟨_,_⟩ ?_,get ⟨_,_⟩ ?_,get ⟨_,_⟩ ?_,get ⟨_,_⟩ ?_⟩ <;>
    simp [Storage.exactBatch,block]

#print axioms acceptedIff
#print axioms direct
#print axioms selected
#print axioms side
#print axioms storedFields
#print axioms readAll

end Ghost.BlockSettlement

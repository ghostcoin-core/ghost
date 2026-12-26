import SettlementStore

namespace Ghost.BlockSettlement

open Ghost.Opening (Holder)
open Ghost.Supply (State Safe testBalances genesis)
open Ghost.ValueFlow (Chain Op)

-- A path is ordered by parent links, not by the order of database writes.
-- A side block can belong to the path a later canonical head selects.
structure Extension (keys : List Holder) (s : State) (n tip work : Nat) (f : Frame) : Prop where
  observed : Observed f
  parent : (block f).parent = tip
  height : (block f).height = n + 1
  width : n + 1 < 2^64
  td : f.step.store.parentTD = some work
  positive : 0 < (block f).difficulty
  miner : f.miner ∈ keys
  gates : allowed keys f.miner f.base s f.limit f.rows

inductive Path (keys : List Holder) (initial : Nat) :
    List Frame → Nat → Nat → State → Prop
  | start : Path keys initial [] Supply.Observed.genesisHash initial (genesis testBalances)
  | extend {fs tip work s f} (prior : Path keys initial fs tip work s)
      (edge : Extension keys s fs.length tip work f) (ok : accepted f) :
    Path keys initial (fs ++ [f]) (block f).hash ((block f).difficulty + work) (value f s)

def trace (fs : List Frame) := fs.flatMap program

def burn (f : Frame) := f.candidate.gas * f.base

def burned (fs : List Frame) := (fs.map burn).sum

variable {keys : List Holder} {s : State} {n tip work initial : Nat}
    {f : Frame} {fs : List Frame}

theorem single (ok : accepted f) (edge : Extension keys s n tip work f) :
    (value f s).retired = s.retired + burn f ∧ f.candidate.gas ≤ f.limit ∧
    read f .td = some ((block f).difficulty + work) := by
  have score := (readAll edge.observed ok edge.td).2.2.2.1
  obtain ⟨_,written,_⟩ := ok
  have cost := chargedGas edge.observed.sameItems written edge.gates
  exact ⟨cost.1,cost.2,score⟩

theorem grows (edge : Extension keys s n tip work f) :
    work < (block f).difficulty + work := Nat.lt_add_of_pos_left edge.positive

theorem continuePath (distinct : keys.Nodup)
    {ps : List Op} (path : Chain .fast keys testBalances n ps s)
    (edge : Extension keys s n tip work f) :
    Chain .fast keys testBalances (n+1) (ps ++ program f) (value f s) := by
  have start := (ValueFlow.fromGenesis distinct path).1
  have paid := rowBlock start edge.miner edge.gates
  rw [program,value,edge.height]
  exact .append path edge.width paid edge.miner

theorem programTrace (distinct : keys.Nodup) (path : Path keys initial fs tip work s) :
    Chain .fast keys testBalances fs.length (trace fs) s := by
  induction path with
  | start => exact .origin
  | @extend fs tip work s f _ edge _ ih =>
    simpa only [trace,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_append,List.length_singleton] using continuePath distinct ih edge

theorem recordedFees (path : Path keys initial fs tip work s) :
    s.retired = burned fs := by
  induction path with
  | start => rfl
  | extend _ edge ok ih =>
    rw [(single ok edge).1,ih]
    simp [burned]

theorem noPrivatePosting (miner : Holder) (s : State) (rs : List Transfer) :
    (applyRows miner s rs).pool = s.pool ∧ (applyRows miner s rs).slots = s.slots := by
  induction rs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    change (applyRows miner (applyOne miner s r) rs).pool = _ ∧
      (applyRows miner (applyOne miner s r) rs).slots = _
    rw [(ih _).1,(ih _).2]
    simp only [applyOne,GasFees.applied,GasFees.settle,GasFees.callState]
    split <;> exact ⟨rfl,rfl⟩

theorem emptyPool (path : Path keys initial fs tip work s) :
    s.pool = ⟨0,0,0⟩ ∧ s.slots = [] := by
  induction path with
  | start => exact ⟨rfl,rfl⟩
  | @extend fs tip work s f _ _ _ ih =>
    obtain ⟨pool,slots⟩ := noPrivatePosting f.miner s f.rows
    exact ⟨pool.trans ih.1,slots.trans ih.2⟩

theorem allReads (path : Path keys initial fs tip work s) (mem : f ∈ fs) :
    read f .body = some (f.bodyBytes f.rows) ∧ read f .receipts = some (receiptValue f) ∧
    read f .header = some (block f).header ∧ f.step.store.root = f.candidate.stateRoot.1 ∧
    f.candidate.gas < 2^64 := by
  induction path with
  | start => contradiction
  | @extend fs tip work s last _ edge ok ih =>
    rcases List.mem_append.mp mem with prev | tail
    · exact ih prev
    · simp only [List.mem_singleton] at tail
      subst f
      have reads := readAll edge.observed ok edge.td
      exact ⟨reads.1,reads.2.1,reads.2.2.1,(storedFields edge.observed ok).2.1,
        Nat.lt_of_le_of_lt (single ok edge).2.1 edge.observed.width⟩

#print axioms single
#print axioms grows
#print axioms continuePath
#print axioms programTrace
#print axioms recordedFees
#print axioms noPrivatePosting
#print axioms emptyPool
#print axioms allReads

end Ghost.BlockSettlement

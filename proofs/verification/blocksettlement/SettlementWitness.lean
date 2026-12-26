import SettlementExample

namespace Ghost.BlockSettlement

open Ghost.Opening (Holder)
open Ghost.Supply (State)

def gates (keys : List Holder) (miner : Holder) (base : Nat) :
    State → Nat → List Transfer → Bool
  | _, _, [] => true
  | s, pool, r :: rs =>
    decide (r.payer ∈ keys) && decide (r.to ∈ keys) && decide (r.offer.base = base) &&
    decide (GasFees.gate r.offer (s.accounts r.payer) pool = .ok) &&
    decide (r.usage.left ≤ r.offer.limit) &&
    gates keys miner base (applyOne miner s r) (pool - cost r) rs

theorem gatesIff (keys : List Holder) (miner : Holder) (base : Nat)
    (s : State) (pool : Nat) (rs : List Transfer) :
    gates keys miner base s pool rs = true ↔ allowed keys miner base s pool rs := by
  induction rs generalizing s pool with
  | nil => simp [gates,allowed]
  | cons r rs ih => simp [gates,allowed,ih,and_assoc]

def headAgrees (e : Event) :=
  decide ((Choice.nodeChoice (Choice.race (projected e))).pick = some (e.head == e.label))

def passes (keys : List Holder) (s : State) (n tip work : Nat) (e : Event) :=
  decide (e.limit < 2^64) &&
  headAgrees e &&
  decide (anchor e.parent = tip) && decide (e.height = n + 1) && decide (n + 1 < 2^64) &&
  decide (e.parentWork = work) && decide (0 < e.difficulty) &&
  decide (e.beneficiary ∈ keys) && gates keys e.beneficiary e.base s e.limit e.transfers

theorem extension {keys : List Holder} {s : State} {n tip work : Nat} {e : Event}
    (ok : passes keys s n tip work e = true) : Extension keys s n tip work (frame e) := by
  simp only [passes,headAgrees,Bool.and_eq_true,decide_eq_true_eq,gatesIff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨width,choice⟩,parent⟩,height⟩,word⟩,td⟩,diff⟩,member⟩,valid⟩ := ok
  exact ⟨observes e width choice,parent,height,word,congrArg some td,diff,member,valid⟩

def advances (e : Event) :=
  decide (Import.nodeImport (input e) = .write true (output ticket e.transfers))

theorem admitted {e : Event} (ok : advances e = true) : accepted (frame e) := by
  unfold advances at ok
  exact ⟨_,of_decide_eq_true ok,rfl⟩

theorem appendEvent {keys : List Holder} {s : State} {fs : List Frame}
    {tip work initial : Nat} {e : Event}
    (prior : Path keys initial fs tip work s)
    (valid : passes keys s fs.length tip work e = true) (ok : advances e = true) :
    Path keys initial (fs ++ [frame e]) e.label (e.difficulty + work) (value (frame e) s) :=
  .extend prior (extension valid) (admitted ok)

def status (e : Event) := if e.head == e.label then Publication.Status.canonical else .side

def compared (e : Event) :=
  headAgrees e &&
  decide ((Choice.race (projected e)).current = some e.priorWork) &&
  decide ((Choice.race (projected e)).candidate = some e.storedWork) &&
  decide ((Import.published (input e) (projected e).pub).map Publication.Outcome.status =
    some (status e)) &&
  (e.head == e.label || e.head == e.prior) &&
  decide ((records 0 e.transfers).map Record.cumulative = e.cumulative)

theorem checksWork {e : Event} (ok : compared e = true) :
    (Choice.nodeChoice (Choice.race (projected e))).pick = some (e.head == e.label) ∧
    (Choice.race (projected e)).current = some e.priorWork ∧
    (Choice.race (projected e)).candidate = some e.storedWork := by
  simp only [compared,headAgrees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨choice,old⟩,fresh⟩,_⟩,_⟩,_⟩ := ok
  exact ⟨choice,old,fresh⟩

theorem matchesPublication {e : Event} (ok : compared e = true) :
    published (frame e) (status e) ∧ (e.head = e.label ∨ e.head = e.prior) ∧
    (records 0 e.transfers).map Record.cumulative = e.cumulative := by
  simp only [compared,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,event⟩,head⟩,rows⟩ := ok
  refine ⟨?_,head,rows⟩
  exact Option.map_eq_some_iff.mp event

def balances (keys : List Holder) (s : State) := keys.map s.accounts

def sameAccounts (keys : List Holder) (s prior : State) (e : Event) :=
  let result := balances keys (value (frame e) s)
  decide (result = e.accounts) &&
    decide ((if e.head == e.label then result else balances keys prior) = e.selectedAccounts)

theorem sameCandidate {keys : List Holder} {s prior : State} {e : Event}
    (ok : sameAccounts keys s prior e = true) :
    balances keys (value (frame e) s) = e.accounts := by
  simp only [sameAccounts,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1

#print axioms gatesIff
#print axioms extension
#print axioms admitted
#print axioms appendEvent
#print axioms checksWork
#print axioms matchesPublication
#print axioms sameCandidate

end Ghost.BlockSettlement

import FlowJournal

namespace Ghost.VMFlow

structure Observation where
  why : Reason
  left : Nat
  counter : Nat
  out : List UInt8
  status : Bool
  gas : Nat
  cumulative : Nat
  remaining : Nat
  pool : Nat
  balances : List Nat
  storage : List Nat
  logs : List Log
  addresses : List Bool
  requests : List (List UInt8 × Nat)
  deriving Repr, DecidableEq

-- Isolate the return-copy operation when a nested call supplied bytes.
-- The outer execution in these extra observations is outside Covered.
structure CopySample where
  reverted : Bool
  buf : List UInt8
  mem : List UInt8
  dst : Nat
  src : Nat
  count : Nat
  after : Option (List UInt8)
  deriving Repr

def copyAgrees (t : CopySample) : Bool :=
  decide (copyReturn t.buf t.mem t.dst t.src t.count = t.after)

structure FixturePeers where
  prewarm : Bool := false
  zero : Bool := false
  policy : Bool := false
  targetLabel : Nat := 0
  peerLabel : Nat := 0
  emptyLabel : Nat := 0
  deriving Repr

structure Trial where
  name : String
  code : List UInt8
  input : List UInt8
  initial : List (Nat × Nat)
  warm : List Nat
  gas : Nat
  intrinsic : Nat
  events : List Event
  observed : Observation
  peers : Option FixturePeers
  trigger : Option Nat
  deriving Repr

def addressLabel (firstByte : Nat) := firstByte * 2^152

def Trial.access (t : Trial) : List Intrinsic.Access :=
  let storage : List Intrinsic.Access := if t.warm = [] then [] else [⟨addressLabel 22,t.warm⟩]
  if (t.peers.getD {}).prewarm then storage ++ [⟨0x1031,[]⟩] else storage

def Trial.offer (t : Trial) : GasFees.Offer :=
  ⟨t.intrinsic+t.gas,20,4,7,if (t.peers.getD {}).zero then 0 else 101⟩

def Trial.balance (t : Trial) := if (t.peers.getD {}).zero then 0 else 19

def Trial.accounts (t : Trial) : List (Nat × Peer) :=
  match t.peers with
  | none => []
  | some f =>
    [(addressLabel 21,{balance := 4000101 - GasFees.prepay t.offer, nonce := 1, label := f.emptyLabel}),
     (addressLabel 22,{balance := t.balance, code := t.code, label := f.targetLabel}),
     (addressLabel 23,{balance := 29, label := f.emptyLabel}),
     (0x1031,{balance := 77, code := [0x60,0xab,0x00], label := f.peerLabel}),
     (0x1032,{balance := 7, label := f.emptyLabel}),
     (0x1034,{nonce := 1, label := f.emptyLabel})]

def Trial.frame (t : Trial) : Program :=
  let block : Context :=
    { coinbase := addressLabel 23, timestamp := 1797256830, number := 257,
      difficulty := 37, chainID := 6777972, history := (List.range 256).map (288-·),
      transaction := 1, txIndex := 1, firstLog := 1, blockHash := 73, emptyCode := (t.peers.getD {}).emptyLabel }
  let oracle := fun xs => (t.observed.requests.lookup xs).getD 0
  let frame : Program :=
    {code := t.code, data := t.input, initial := t.initial, context := block,
     peers := t.accounts, digest := oracle, policies := if (t.peers.getD {}).policy then [0x1031] else []}
  publicFrame frame t.offer (addressLabel 21) (addressLabel 22) t.balance 817000 t.access

def Trial.program (t : Trial) : Program :=
  let threshold := t.trigger.bind fun index => cutoff t.frame index (start t.frame t.gas)
  {t.frame with cancelAt := threshold}

def summary (p : Program) (o : GasFees.Offer) (h : Halt) : Observation :=
  let u := usage h
  let recpt := receipt o 17000 h
  let pool := GasFees.returnGas o u (GasFees.buy o 4000101 800000).pool
  let c := p.context
  let posted := routed c.address (c.balance+p.value) h.why
  let payer := 4000101 - GasFees.prepay o - transfer p h
  let others := if p.peers.isEmpty then [] else
    [0x1031,0x1032,0x1033,0x1034].map fun b => posted b (lookupPeer p b).balance
  let balances := [posted c.sender payer + GasFees.returnValue o u,
    posted c.address (c.balance+transfer p h), posted c.coinbase 29 + GasFees.reward o u] ++ others
  let visibleAddresses := if h.why.success then h.world.addresses else p.prepared
  let warm := [0x1031,0x1032,0x1033,0x1034].map fun addr => decide (addr ∈ visibleAddresses)
  ⟨h.why,u.left,u.counter,recpt.output,recpt.status,recpt.gas,recpt.cumulative,
    GasFees.remaining o u,pool,balances,(List.range 7).map (finalSlot p h),receiptLogs p h,warm,
    h.world.requests.map (fun xs => (xs,digestWord p xs))⟩

def Trial.accepts (t : Trial) : Bool :=
  let entry := accountEntry t.program t.access 62744 t.offer 4000101 800000
  decide (t.program.code.length + 32 < 2^63) && supported t.program &&
  decide (t.gas < 2^63) && decide (t.events.length ≤ t.gas + 1) &&
  decide (t.warm = prewarmed (addressLabel 22) t.access) &&
  decide (Intrinsic.payload (Intrinsic.measure t.input t.access) ≤ Intrinsic.accountLimit) &&
  decide (t.intrinsic = initialCost t.program t.access 62744) &&
  decide (GasFees.gate t.offer 4000101 800000 = .ok) &&
  decide (entry.verdict = .ready) && decide (entry.purchase.left = t.gas)

def matchesTrace (t : Trial) (tr : Trace) :=
  decide (tr.events = t.events) && decide (summary t.program t.offer tr.halt = t.observed)

def check (t : Trial) :=
  t.accepts && match run t.program t.events.length (start t.program t.gas) with
    | none => false
    | some tr => matchesTrace t tr

theorem fixtureFee : Intrinsic.extra .account 1 = some 62744 := by decide

theorem canonical {t : Trial} (checked : check t) :
    ∃ tr qs, run t.program (t.gas+1) (start t.program t.gas) = some tr ∧
      Result t.program t.gas (start t.program t.gas) tr ∧
      tr.events = t.events ∧ summary t.program t.offer tr.halt = t.observed ∧
      Settled t.program t.offer t.gas t.intrinsic 17000 800000 4000101 817000 tr qs := by
  simp only [check,Trial.accepts,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨wide,profile⟩,small⟩,enough⟩,_⟩,_⟩,_⟩,gate⟩,_⟩,_⟩,test⟩ := checked
  cases short : run t.program t.events.length (start t.program t.gas) with
  | none => simp [short] at test
  | some tr =>
    simp only [short,matchesTrace,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨path,len⟩ := sound short
    have outcome := executed wide ((supportExact t.program).mp profile) (beginFrame t.program t.gas small) path
    obtain ⟨qs,budget⟩ := settle (intrinsic := t.intrinsic) (before := 17000) (limit := 817000)
      wide profile small (GasFees.accepted.mp gate) rfl rfl rfl (by decide) path
    exact ⟨tr,qs,complete path (Nat.le_trans len enough),outcome,test.1,test.2,budget⟩

-- No fixture can silently use the default observation. This includes
-- repeated reads and successful requests made before a later frame fault.
theorem coveredQuery (f : List UInt8 → Nat) (inputs : List (List UInt8))
    (xs : List UInt8) (hit : xs ∈ inputs) :
    (inputs.map (fun key => (key,f key))).lookup xs = some (f xs) := by
  induction inputs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases same : xs = y
    · subst y; simp
    · have ne : (xs == y) = false := Bool.eq_false_iff.mpr (fun h => same (eq_of_beq h))
      have rest : xs ∈ ys := by simpa [same] using hit
      simp [List.lookup,ne,ih rest]

theorem observedDigest {t : Trial} {h : Halt}
    (result : summary t.program t.offer h = t.observed)
    (xs : List UInt8) (hit : xs ∈ h.world.requests) :
    t.observed.requests.lookup xs = some (digestWord t.program xs) := by
  rw [← result]
  exact coveredQuery (digestWord t.program) h.world.requests xs hit

theorem trialSchedule {t : Trial} {index : Nat} (checked : check t)
    (selected : t.trigger = some index) :
    ∃ tr qs, timedRun t.frame (t.gas+1) index (start t.frame t.gas) = some tr ∧
      tr.events = t.events ∧ summary t.program t.offer tr.halt = t.observed ∧
      Settled t.program t.offer t.gas t.intrinsic 17000 800000 4000101 817000 tr qs := by
  obtain ⟨tr,qs,done,_,same,observed,charges⟩ := canonical checked
  simp only [check,Trial.accepts,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨wide,profile⟩,small⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := checked
  have choose : t.program = scheduled t.frame index (start t.frame t.gas) := by
    simp [Trial.program,scheduled,selected]
  rw [choose] at wide profile done
  refine ⟨tr,qs,?_,same,observed,charges⟩
  rw [← scheduledRun (p := t.frame) wide ((supportExact _).mp profile) (beginFrame _ _ small)]
  exact done

end Ghost.VMFlow

#print axioms Ghost.VMFlow.fixtureFee
#print axioms Ghost.VMFlow.canonical
#print axioms Ghost.VMFlow.coveredQuery
#print axioms Ghost.VMFlow.observedDigest
#print axioms Ghost.VMFlow.trialSchedule

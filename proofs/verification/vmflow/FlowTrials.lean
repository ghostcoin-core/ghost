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
-- The extra cases compare the copy itself independently of the caller.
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

-- A separate sequence of depth-two observations, captured before the
-- parent overwrites any input bytes. The compiled child programs are
-- restricted to bytecode that neither reads nor writes persistent state.
structure ChildTrial where
  exchange : Contact
  events : List Event
  deriving Repr

def isolated (p : Program) : Bool :=
  (List.range p.code.length).all fun i =>
    !(VMStack.isInstruction p.code i) ||
      [0,52,54,55,83,95,96,243,253,254].contains (VMStack.getOp p.code i)

def ChildTrial.program (parent : Program) (t : ChildTrial) : Program :=
  let x := t.exchange
  {code := (lookupPeer parent x.address).code, data := x.input, value := x.value}

def childResult (h : Halt) : VMCalls.Child :=
  let result := if h.why.success then VMCalls.Exit.success
    else if h.why = .reverted then .revert else .exception
  ⟨result,(usage h).left,if h.why.exceptional then [] else h.output⟩

def childCheck (parent : Program) (t : ChildTrial) :=
  let p := t.program parent
  let x := t.exchange
  let gas := x.gas
  x.allowed && isolated p && supported p &&
  decide (p.code.length + 32 < 2^63) && decide (gas < 2^63) &&
  decide (t.events.length ≤ gas+1) &&
  if p.code.isEmpty then t.events.isEmpty && decide (x.child = ⟨.success,gas,[]⟩)
  else match run p t.events.length (start p gas) with
    | none => false
    | some tr => decide (tr.events = t.events) && decide (childResult tr.halt = x.child)

theorem verifiedChild {parent : Program} {t : ChildTrial} (checked : childCheck parent t) :
    let p := t.program parent
    let x := t.exchange
    x.allowed ∧ isolated p ∧
      ((p.code = [] ∧ t.events = [] ∧ x.child = ⟨.success,x.gas,[]⟩) ∨
       ∃ tr, run p (x.gas+1) (start p x.gas) = some tr ∧ Result p x.gas (start p x.gas) tr ∧
        tr.events = t.events ∧ childResult tr.halt = x.child) := by
  simp only [childCheck,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at checked
  obtain ⟨⟨⟨⟨⟨⟨allowed,pure⟩,profile⟩,wide⟩,small⟩,enough⟩,test⟩ := checked
  refine ⟨allowed,pure,?_⟩
  split at test
  next noCode =>
    simp only [Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at test
    exact .inl ⟨noCode,test⟩
  next _ =>
    split at test
    · contradiction
    next tr done =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at test
      have path := sound done
      have valid := executed wide ((supportExact _).mp profile) (beginFrame _ _ small) path.1
      exact .inr ⟨tr,complete path.1 (Nat.le_trans path.2 enough),valid,test⟩

structure FixturePeers where
  prewarm : Bool := false
  zero : Bool := false
  policy : Bool := false
  targetLabel : Nat := 0
  peerLabel : Nat := 0
  emptyLabel : Nat := 0
  code : List UInt8 := []
  nested : List ChildTrial := []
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

def Trial.nested (t : Trial) := (t.peers.getD {}).nested

def Trial.accounts (t : Trial) : List (Nat × Peer) :=
  match t.peers with
  | none => []
  | some f =>
    [(addressLabel 21,{balance := 4000101 - GasFees.prepay t.offer, nonce := 1, label := f.emptyLabel}),
     (addressLabel 22,{balance := t.balance, code := t.code, label := f.targetLabel}),
     (addressLabel 23,{balance := 29, label := f.emptyLabel}),
     (0x1031,{balance := 77, code := f.code, label := f.peerLabel}),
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
     children := t.nested.map (fun child => child.exchange.child)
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
  (decide (tr.events = t.events) && decide (summary t.program t.offer tr.halt = t.observed)) &&
  (decide (tr.halt.world.contacts = t.nested.map ChildTrial.exchange) && t.nested.all (childCheck t.program))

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
    exact ⟨tr,qs,complete path (Nat.le_trans len enough),outcome,test.1.1,test.1.2,budget⟩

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

theorem trialContacts {t : Trial} (checked : check t) {tr : Trace}
    (done : run t.program (t.gas+1) (start t.program t.gas) = some tr) :
    tr.halt.world.contacts = t.nested.map ChildTrial.exchange ∧
    t.nested.all (childCheck t.program) := by
  simp only [check,Bool.and_eq_true] at checked
  obtain ⟨_,test⟩ := checked
  split at test
  · contradiction
  next other short =>
    have same := unique (sound done).1 (sound short).1
    subst other
    simp only [matchesTrace,Bool.and_eq_true,decide_eq_true_eq] at test
    exact test.2

theorem matchedTrial {t : Trial} (checked : check t) {tr : Trace}
    (done : run t.program (t.gas+1) (start t.program t.gas) = some tr) :
    MatchesChildren t.program tr := by
  obtain ⟨contacts,samples⟩ := trialContacts checked done
  unfold MatchesChildren
  rw [contacts,List.map_map]
  refine ⟨rfl,List.all_eq_true.mpr ?_⟩
  intro x present
  obtain ⟨child,seen,rfl⟩ := List.mem_map.mp present
  exact (verifiedChild (List.all_eq_true.mp samples _ seen)).1

end Ghost.VMFlow

#print axioms Ghost.VMFlow.verifiedChild
#print axioms Ghost.VMFlow.fixtureFee
#print axioms Ghost.VMFlow.canonical
#print axioms Ghost.VMFlow.coveredQuery
#print axioms Ghost.VMFlow.observedDigest
#print axioms Ghost.VMFlow.trialSchedule
#print axioms Ghost.VMFlow.trialContacts
#print axioms Ghost.VMFlow.matchedTrial

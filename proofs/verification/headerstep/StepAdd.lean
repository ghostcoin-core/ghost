import StepPublish

namespace Ghost.HeaderStep

open Ghost.HeaderParse

def verify (c : Inputs) (h : Parsed) (key : Nat) :=
  (c.verify h.bytes (threshold c h) key).map Fault.seal

def gate (c : Inputs) (check : Bool) (h : Parsed) : Option Fault :=
  if check then
    match keyFor c h with
    | none => some .missingKeyBlock
    | some key => verify c h key
  else none

def admit (c : Inputs) (s : State) (b : Block) : Outcome :=
  if ahead c b.time then .error .tooFarAhead
  else .ok (publish s b)

def complete (c : Inputs) (s : State) (b : Block) (error : Option Fault) : Outcome :=
  match error with
  | some why => .error why
  | none => admit c s b

def add (c : Inputs) (check : Bool) (s : State) (h : Parsed) : Outcome :=
  if (lookup s.held (name h)).isSome then .ok (s,.alreadyHeld)
  else
    match lookup s.held (parent h) with
    | none => .error .unknownParent
    | some p =>
      match extension c p h with
      | .error why => .error why
      | .ok total => complete c s (child p h total) (gate c check h)

def addBytes (d : Digest) (c : Inputs) (check : Bool) (s : State) (raw : Bytes) : Outcome :=
  match parse d raw with
  | .error why => .error (.header why)
  | .ok h => add c check s h

theorem duplicate {c : Inputs} {check : Bool} {s : State} {h : Parsed} {b : Block}
    (known : lookup s.held (name h) = some b) : add c check s h = .ok (s,.alreadyHeld) := by
  simp [add,known]

theorem disconnected {c : Inputs} {check : Bool} {s : State} {h : Parsed}
    (fresh : lookup s.held (name h) = none) (missing : lookup s.held (parent h) = none) :
    add c check s h = .error .unknownParent := by simp [add,fresh,missing]

theorem connected_step {c : Inputs} {check : Bool} {s : State} {h : Parsed} {p : Block}
    (fresh : lookup s.held (name h) = none) (hit : lookup s.held (parent h) = some p) :
    add c check s h =
      match extension c p h with
      | .error why => .error why
      | .ok total => complete c s (child p h total) (gate c check h) := by
  simp [add,fresh,hit]

theorem regular_key {c : Inputs} {h : Parsed} :
    gate c regular h = none ↔ ∃ k, keyFor c h = some k ∧ c.verify h.bytes (threshold c h) k = none := by
  unfold gate regular verify
  cases keyFor c h <;> simp

theorem saved_key (c : Inputs) (h : Parsed) : gate c saved h = none := rfl

theorem no_key {c : Inputs} {h : Parsed} (missing : keyFor c h = none) :
    gate c regular h = some .missingKeyBlock := by simp [gate,regular,missing]

theorem seal_outcome {c : Inputs} {h : Parsed} {k : Nat} (key : keyFor c h = some k) :
    gate c regular h = (c.verify h.bytes (threshold c h) k).map Fault.seal := by
  simp [gate,regular,key,verify]

theorem check_before_clock {c : Inputs} {s : State} {b : Block} {why : Fault} :
    complete c s b (some why) = .error why := rfl

theorem complete_exact {c : Inputs} {s : State} {b : Block} {error : Option Fault}
    {next : State} {a : Added} :
    complete c s b error = .ok (next,a) ↔
      error = none ∧ ¬ahead c b.time ∧ publish s b = (next,a) := by
  cases error <;> simp [complete,admit]
  split <;> simp_all <;> omega

def Ready (c : Inputs) (check : Bool) (s : State) (h : Parsed) (p : Block) (total : Nat) :=
  lookup s.held (name h) = none ∧ lookup s.held (parent h) = some p ∧
  Extends c p h total ∧ gate c check h = none ∧ h.fields.timestamp ≤ c.now + c.drift

theorem ready_step {c : Inputs} {check : Bool} {s : State} {h : Parsed} {p : Block} {total : Nat}
    (ok : Ready c check s h p total) :
    add c check s h = .ok (publish s (child p h total)) := by
  obtain ⟨fresh,found,ext,key,clock⟩ := ok
  have width := ext.2.2.2.1
  have time := (drift_exact c (show h.fields.timestamp < 2^64 by omega)).mpr clock
  rw [connected_step fresh found,extension_exact.mpr ext,key]
  simp [complete,admit,child,time]

theorem add_exact {c : Inputs} {check : Bool} {s next : State} {h : Parsed} {a : Added} :
    add c check s h = .ok (next,a) ↔
      ((lookup s.held (name h)).isSome = true ∧ (s,Added.alreadyHeld) = (next,a)) ∨
      ∃ p total, Ready c check s h p total ∧ publish s (child p h total) = (next,a) := by
  constructor
  · intro ok
    cases fresh : lookup s.held (name h) with
    | some b => exact .inl ⟨rfl,Decision.ok.inj ((duplicate fresh).symm.trans ok)⟩
    | none =>
      cases hit : lookup s.held (parent h) with
      | none => rw [disconnected fresh hit] at ok; contradiction
      | some p =>
        rw [connected_step fresh hit] at ok
        cases ex : extension c p h with
        | error why => rw [ex] at ok; contradiction
        | ok total =>
          rw [ex] at ok
          have ext := extension_exact.mp ex
          have bound := ext.2.2.2.1
          obtain ⟨key,time,result⟩ := complete_exact.mp ok
          have clock := (drift_exact c (show h.fields.timestamp < 2^64 by omega)).mp time
          exact .inr ⟨p,total,⟨fresh,hit,ext,key,clock⟩,result⟩
  · rintro (⟨known,pair⟩|⟨p,total,ready,pair⟩)
    · simp [add,known,pair]
    · rw [ready_step ready,pair]

theorem saved_follows_regular {c : Inputs} {s next : State} {h : Parsed} {a : Added}
    (ok : add c regular s h = .ok (next,a)) : add c saved s h = .ok (next,a) := by
  rw [add_exact] at *
  rcases ok with known|⟨p,total,⟨fresh,hit,ext,_,time⟩,update⟩
  · exact .inl known
  · exact .inr ⟨p,total,⟨fresh,hit,ext,rfl,time⟩,update⟩

theorem raw_error {d : Digest} {c : Inputs} {check : Bool} {s : State} {raw : Bytes} {why : Error}
    (h : Fails raw why) : addBytes d c check s raw = .error (.header why) := by
  rw [addBytes,parse_error.mpr (failure_exact.mpr h)]

theorem raw_exact {d : Digest} {c : Inputs} {check : Bool} {s next : State} {raw : Bytes} {a : Added} :
    addBytes d c check s raw = .ok (next,a) ↔
      ∃ vs, Header raw vs ∧ add c check s ⟨raw,linkFields d raw vs⟩ = .ok (next,a) := by
  simp only [addBytes,parse,← decode_exact]
  cases decode raw <;> simp

#print axioms duplicate
#print axioms disconnected
#print axioms connected_step
#print axioms regular_key
#print axioms saved_key
#print axioms no_key
#print axioms seal_outcome
#print axioms check_before_clock
#print axioms complete_exact
#print axioms ready_step
#print axioms add_exact
#print axioms saved_follows_regular
#print axioms raw_error
#print axioms raw_exact

end Ghost.HeaderStep

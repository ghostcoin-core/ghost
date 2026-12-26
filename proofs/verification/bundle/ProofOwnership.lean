import Schedule

namespace Ghost.Bundle.Ownership

/- The heap tracks proof fields alone. A slot is a logical allocation, not
   a Go address. The decoder uses the first fresh slot for CopyBytes.
   A verifier may keep its argument and replace every byte it owns.
   No decision about the validity of the proof is made here. -/
abbrev Bytes := Option (List UInt8)
abbrev Heap := Nat → Bytes

def put (h : Heap) (slot : Nat) (value : Bytes) : Heap :=
  fun i => if i = slot then value else h i

structure Offer where
  heap : Heap
  owner : Option Nat
  argument : Nat
  capacity : Nat
  next : Nat

def handoff (move : Bool) (h : Heap) (owner fresh : Nat) : Offer :=
  let size := ((h owner).getD []).length
  if move then ⟨h, none, owner, size, fresh⟩
  else ⟨put h fresh (h owner), some owner, fresh, size, fresh + 1⟩

/-- Standalone verification receives the caller's slice. Every other
    route starts from a private copy of the decoded field. -/
def offer (route : Route) (move : Bool) (h : Heap) (src fresh : Nat) : Offer :=
  if route = .bundleVerify then handoff move h src fresh
  else handoff move (put h fresh (h src)) fresh (fresh + 1)

def node (r : Route) := offer r (transfers r)
def prior (r : Route) := offer r false

def applies : Route → Bool
  | .coinApply | .dataApply | .policyApply | .bundleApply => true
  | _ => false

def exposes : Route → Bool
  | .coinCheck | .dataCheck | .policyCheck | .bundleCheck => true
  | _ => false

theorem ownershipSelection (r : Route) : transfers r = applies r := by
  cases r <;> rfl

theorem callbackView (r : Route) (h : Heap) (src fresh : Nat) :
    let a := node r h src fresh
    a.heap a.argument = h src ∧ a.capacity = ((h src).getD []).length ∧
      fresh ≤ a.argument ∧ a.argument < a.next := by
  cases r <;> simp [node, offer, handoff, transfers, put] <;> omega

theorem clearedOnTransfer (r : Route) (act : applies r = true)
    (h : Heap) (src fresh : Nat) :
    let a := node r h src fresh
    a.owner = none ∧ a.argument = fresh ∧ a.next = fresh + 1 := by
  cases r <;> simp_all [node, offer, handoff, transfers, applies]

/-- Any callback write leaves every older allocation unchanged. This
    includes the caller's envelope and arguments retained by earlier calls. -/
def written (a : Offer) (bytes : Bytes) := put a.heap a.argument bytes

theorem earlierStorage (r : Route) (h : Heap) (src fresh i : Nat)
    (old : i < fresh) (bytes : Bytes) :
    written (node r h src fresh) bytes i = h i := by
  have l : i ≠ fresh := by omega
  have m : i ≠ fresh + 1 := by omega
  cases r <;> simp [written, node, offer, handoff, transfers, put, l, m]

theorem returnedProof (r : Route) (showing : exposes r = true)
    (h : Heap) (src fresh : Nat) (bytes : Bytes) :
    let a := node r h src fresh
    a.owner.map (written a bytes) = some (h src) := by
  cases r <;> simp_all [exposes, written, node, offer, handoff, transfers, put]

/-- A later call can choose its route, input and retained bytes
    independently of the preceding one. -/
def later (h : Heap) (fresh : Nat) : List (Route × Nat × Bytes) → Heap
  | [] => h
  | (r, src, x) :: rest =>
      let a := node r h src fresh
      later (written a x) a.next rest

theorem earlierStorageMany (h : Heap) (fresh i : Nat) (old : i < fresh)
    (rest : List (Route × Nat × Bytes)) :
    later h fresh rest i = h i := by
  induction rest generalizing h fresh with
  | nil => rfl
  | cons step rest ih =>
    rcases step with ⟨r, src, x⟩
    have bounds := (callbackView r h src fresh).2.2
    have lt : i < (node r h src fresh).next :=
      Nat.lt_trans (Nat.lt_of_lt_of_le old bounds.1) bounds.2
    simp only [later]
    rw [ih _ _ lt]
    exact earlierStorage r h src fresh i old x

theorem retainedAcrossCalls (r : Route) (h : Heap) (src fresh : Nat)
    (x : Bytes) (rest : List (Route × Nat × Bytes)) :
    let a := node r h src fresh
    later (written a x) a.next rest a.argument = x := by
  have bound := (callbackView r h src fresh).2.2.2
  dsimp only
  rw [earlierStorageMany _ _ _ bound]
  simp [written, put]

/-- The two executions use the same non-proof inputs and settlement
    result. A refusal propagates its error and returns no proof. -/
def observe {ε α : Type} (r : Route) (a : Offer) (src : Nat)
    (verify : Bytes → Nat → Option ε × Bytes) (settle : α) :
    Except ε α × Bytes × Option Bytes × Bytes :=
  let reply := verify (a.heap a.argument) a.capacity
  let post := written a reply.2
  let result := match reply.1 with
    | some err => Except.error err
    | none => Except.ok settle
  let visible := if exposes r && reply.1.isNone then a.owner.map post else none
  (result, post src, visible, post a.argument)

theorem verifierEquivalent {ε α : Type} (r : Route) (h : Heap) (src fresh : Nat)
    (live : src < fresh) (verify : Bytes → Nat → Option ε × Bytes) (settle : α) :
    observe r (node r h src fresh) src verify settle =
      observe r (prior r h src fresh) src verify settle := by
  have l : src ≠ fresh := by omega
  have m : src ≠ fresh + 1 := by omega
  cases r <;> simp [observe, node, prior, offer, handoff, transfers,
    exposes, written, put, l, m]

theorem avoidedCopy (r : Route) (h : Heap) (src fresh : Nat)
    (size : applies r = true → ((h src).getD []).length = proofBytes) :
    ((prior r h src fresh).next - (node r h src fresh).next) *
        ((h src).getD []).length = if applies r then 1638400 else 0 := by
  cases r <;> simp_all [node, prior, offer, handoff, transfers, applies, proofBytes]

end Ghost.Bundle.Ownership

#print axioms Ghost.Bundle.Ownership.ownershipSelection
#print axioms Ghost.Bundle.Ownership.callbackView
#print axioms Ghost.Bundle.Ownership.clearedOnTransfer
#print axioms Ghost.Bundle.Ownership.earlierStorage
#print axioms Ghost.Bundle.Ownership.returnedProof
#print axioms Ghost.Bundle.Ownership.earlierStorageMany
#print axioms Ghost.Bundle.Ownership.retainedAcrossCalls
#print axioms Ghost.Bundle.Ownership.verifierEquivalent
#print axioms Ghost.Bundle.Ownership.avoidedCopy

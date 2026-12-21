import HoldView
import Binding

namespace Ghost.HoldCheck
open Opening

/-- The local network identity includes the client's complete chain
    configuration. The expected packet also holds the verifier-selected
    chain ID, genesis digest and the original five context words. -/
structure Request where
  configuration : Nat
  height : Nat
  expected : Packet

def Request.roots (r : Request) : Question Digest :=
  ⟨r.configuration,r.height,r.expected.contextDigest 0,r.expected.contextDigest 32⟩

def Request.challenge (r : Request) := r.expected.contextDigest 96

abbrev Book := Digest → Slot

structure VerifiedRows (K : Opening.Hash) (r : Request) (x : Packet) (t : Trace) : Prop where
  proof : Holding K x t
  fields : HoldFields x t
  bound : Bound K holdLayout x t
  guard : Agrees K (holdLayout.message x) (holdLayout.message r.expected)
  digest : x.binding = K (holdLayout.message r.expected)

variable {K : Opening.Hash} {r : Request} {x : Packet} {t : Trace}

theorem statement (rows : VerifiedRows K r x t) :
    holdLayout.message x = holdLayout.message r.expected := by
  apply rows.guard
  exact (bindingDigest bindingFormat.2.2.1 rows.bound).symm.trans rows.digest

theorem parameters (rows : VerifiedRows K r x t) :
    x.network = r.expected.network ∧
    x.contextDigest 0 = r.roots.root ∧ x.contextDigest 32 = r.roots.markers ∧
    x.contextDigest 64 = r.expected.contextDigest 64 ∧ x.contextDigest 96 = r.challenge ∧
    x.contextDigest 128 = r.expected.contextDigest 128 := by
  have same : holdLayout.fields x = holdLayout.fields r.expected :=
    vectorInjective (List.append_cancel_left (statement rows))
  exact ⟨sameNetwork same holdChainRoute holdGenesisRoute (by decide),
    sameContext same holdRootRoute (by decide),sameContext same holdSetRoute (by decide),
    sameContext same holdVerifierRoute (by decide),sameContext same holdChallengeRoute (by decide),
    sameContext same holdCfRoute (by decide)⟩

theorem fingerprintMatches (rows : VerifiedRows K r x t) :
    (heldInput x t).content = r.expected.requested := by
  rw [holdContentMatches rows.fields]
  exact congrArg (fun d : Digest => fun i => (d i).val) (parameters rows).2.2.2.2.2

theorem commonStatement {q : Request} (a : VerifiedRows K q x t) (b : VerifiedRows K r x t) :
    q.expected.network = r.expected.network ∧ q.roots.root = r.roots.root ∧
    q.roots.markers = r.roots.markers ∧ q.expected.contextDigest 64 = r.expected.contextDigest 64 ∧
    q.challenge = r.challenge ∧ q.expected.requested = r.expected.requested := by
  obtain ⟨p,u,v,w,c,_⟩ := parameters a
  obtain ⟨p',u',v',w',c',_⟩ := parameters b
  exact ⟨p.symm.trans p',u.symm.trans u',v.symm.trans v',w.symm.trans w',c.symm.trans c',
    (fingerprintMatches a).symm.trans (fingerprintMatches b)⟩

variable [DecidableEq Digest] {v : View Digest} {a b : Nat} {book : Book} {valid : Bool}

def accepted (r : Request) (v : View Digest) (book : Book) (a b : Nat) (valid : Bool) :=
  (answer v r.roots valid a b (book r.challenge)).1 = .accepted

theorem fresh (ok : accepted r v book a b valid) (sound : valid = true → VerifiedRows K r x t) :
    ∃ d, book (x.contextDigest 96) = some ⟨d,false⟩ ∧ a < d ∧ b < d ∧
      v.network = r.configuration ∧ r.height + depth ≤ v.tip ∧
      v.dataAt r.height = some (x.contextDigest 0) ∧ v.markersAt v.tip = some (x.contextDigest 32) := by
  obtain ⟨net,lag,root,markers,proof,d,prior,s,f⟩ := acceptedIff.mp ok
  obtain ⟨_,slot,tip,_,key,_⟩ := parameters (sound proof)
  refine ⟨d,?_,s,f,net,lag,?_,?_⟩
  · rwa [key]
  · rw [slot]; exact root
  · rw [tip]; exact markers

theorem answerMeans (ok : accepted r v book a b valid)
    (sound : valid = true → VerifiedRows K r x t)
    {s ix path} (now : CurrentIndex K x t s ix path) :
    (heldInput x t).content = r.expected.requested ∧
    v.dataAt r.height = some ((holdPath t).fold K nodeDataTree ((heldInput x t).commitment K) nodeDepth) ∧
    v.markersAt v.tip = some ((setPath t).fold K nodeIntervalTree (K (intervalMessage t)) setDepth) ∧
    s ((heldInput x t).slot K) = 0 ∧ replay s [.holding x] = (s,[]) := by
  have rows := sound (acceptedIff.mp ok).2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,data,markers⟩ := fresh ok sound
  obtain ⟨member,unused⟩ := authenticatedInputs rows.proof
  rw [member] at data
  rw [unused] at markers
  exact ⟨fingerprintMatches rows,data,markers,(holdingUnspent rows.proof now).1,
    holdingDoesNotSpend s x⟩

theorem afterUse {u : Use} {s es ix path}
    (sound : valid = true → VerifiedRows K r x t) (steps : Sound K es)
    (stable : Stable (u.input.slot K) s es) (won : u ∈ (replay s es).2)
    (same : u.input = heldInput x t) (now : CurrentIndex K x t (replay s es).1 ix path) :
    ¬ accepted r v book a b valid := by
  intro ok
  have rows := sound (acceptedIff.mp ok).2.2.2.2.1
  exact noHoldAfterRetainedUse steps stable won same rows.proof now

end Ghost.HoldCheck

#print axioms Ghost.HoldCheck.statement
#print axioms Ghost.HoldCheck.parameters
#print axioms Ghost.HoldCheck.fingerprintMatches
#print axioms Ghost.HoldCheck.commonStatement
#print axioms Ghost.HoldCheck.fresh
#print axioms Ghost.HoldCheck.answerMeans
#print axioms Ghost.HoldCheck.afterUse

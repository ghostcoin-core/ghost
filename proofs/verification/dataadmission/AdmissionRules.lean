import AdmissionOrder

namespace Ghost.DataAdmission
open RevealEncoding

def Current (s : Snapshot) := s.now.tip = s.recordTip ∧ s.spent = false
def InRange (a : Amount) :=
  0 < HeaderParse.integer a.val ∧ HeaderParse.integer a.val ≤ 250000000000000000
def Quoted (s : Snapshot) (t : Terms) := ∃ a, s.now.quote .data t.fee.val = .ok a
def Matches (s : Snapshot) (q : Question) :=
  q.params = ⟨s.chainId,[0,1],s.genesis⟩ ∧ q.root = s.root ∧ q.fingerprint = s.fingerprint ∧
    q.observedRoot = some q.markerRoot

theorem feeIff (a : Amount) : allowedFee (HeaderParse.integer a.val) = true ↔ InRange a := by
  simp [InRange,allowedFee]; omega

theorem releaseIff (s : Snapshot) (t : Terms) :
    (run (release s t)).reason = none ↔ Current s ∧ InRange t.fee ∧ s.owns = true ∧ Quoted s t := by
  simp [allGates,Clear,release,statusIff,pass,quoteIff,feeIff,Current,Quoted]

theorem holdIff (s : Snapshot) (q : Question) :
    (run (hold s q)).reason = none ↔ Current s ∧ q.valid = true ∧ Matches s q ∧ s.owns = true := by
  simp [allGates,Clear,hold,statusIff,pass,Current,Matches,parameters,and_assoc]

theorem successfulRequest {s : Snapshot} {t : Terms} (ok : (run (release s t)).reason = none) :
    (run (release s t)).calls = [.owner,.price t.fee.val,.domain] := by
  rw [allCalls ok]; simp [release,status,calls]

theorem successfulHold {s : Snapshot} {q : Question} (ok : (run (hold s q)).reason = none) :
    (run (hold s q)).calls = [.context,.domain,.witness,.owner] := by
  rw [allCalls ok]; simp [hold,status,calls]

theorem stale {s : Snapshot} (old : s.now.tip ≠ s.recordTip) (t : Terms) (q : Question) :
    run (release s t) = ⟨some .wrongTip,[]⟩ ∧ run (hold s q) = ⟨some .wrongTip,[]⟩ := by
  simp [release,hold,run,status,old]

theorem alreadySpent {s : Snapshot} (now : s.now.tip = s.recordTip) (spent : s.spent = true)
    (t : Terms) (q : Question) :
    run (release s t) = ⟨some .spent,[]⟩ ∧ run (hold s q) = ⟨some .spent,[]⟩ := by
  simp [release,hold,run,status,now,spent,reject]

theorem beforeOwner {s : Snapshot} {t : Terms} (current : Current s) (out : ¬InRange t.fee) :
    run (release s t) = ⟨some .fee,[]⟩ := by
  have fail := Bool.eq_false_iff.mpr (mt (feeIff _).mp out)
  simp [run,release,fail,reject,status,current.1,current.2]

theorem ownerBeforePrice {s : Snapshot} {t : Terms} (current : Current s) (bounded : InRange t.fee)
    (no : s.owns = false) : run (release s t) = ⟨some .wrongKey,[.owner]⟩ := by
  simp [run,release,status,current.1,current.2,(feeIff _).mpr bounded,no,reject]

theorem beforeWitness {s : Snapshot} {q : Question} (current : Current s) (valid : q.valid = true)
    (different : q.params ≠ parameters s ∨ q.root ≠ s.root ∨ q.fingerprint ≠ s.fingerprint) :
    run (hold s q) = ⟨some .recordMismatch,[.context,.domain]⟩ := by
  simp only [hold,run,status,current.1,current.2,valid,reject]
  split <;> simp_all <;> grind

theorem missingRoot {s : Snapshot} {q : Question} (current : Current s) (valid : q.valid = true)
    (params : q.params = parameters s) (root : q.root = s.root)
    (fingerprint : q.fingerprint = s.fingerprint) (missing : q.observedRoot = none) :
    run (hold s q) = ⟨some .recordMismatch,[.context,.domain,.witness]⟩ := by
  simp [hold,run,status,current.1,current.2,valid,reject,params,root,fingerprint,missing]

#print axioms feeIff
#print axioms releaseIff
#print axioms holdIff
#print axioms successfulRequest
#print axioms successfulHold
#print axioms stale
#print axioms alreadySpent
#print axioms beforeOwner
#print axioms ownerBeforePrice
#print axioms beforeWitness
#print axioms missingRoot

end Ghost.DataAdmission

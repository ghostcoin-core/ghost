import DepositCases
import BoundRows
import CashCases

namespace Ghost.Opening
namespace Samples

theorem digestReported {a b : Digest} {t r} (p : Reports t r a) (q : Reports t r b) :
    a = b := by
  have limbs := unpack (digestBound a) (digestBound b) (by
    intro j
    rw [Nat.mod_eq_of_lt (smallPair (digestBound a) j),← p j,q j])
  exact digestEq (vectorEq limbs)

theorem sameFunding {s : DepositBytes} {d K u o}
    (signedCall : s.request d) (receipt : s.report K d) (member : MemberRows K u)
    (terms : d.value = Terms.value o) (kind : d.kind = u.kind)
    (amount : d.value = u.input.value) (fp : K u.input.fp = d.fp)
    (position : u.path.pos nodeDepth = s.loc.position) :
    Funded K o d.fp u s.loc u.path := by
  have shape : u.input.message K = depositFields d.kind d.fp d.value := by
    rw [kind,amount,← fp]
    unfold Input.message
    rw [show u.input.kind = u.kind from rfl]
    cases u.kind <;> rfl
  have exactLeaf : u.input.commitment K = s.recorded := by
    rw [commitmentMessage,shape,← depositMessage K d.kind d.fp d.value]
    exact receipt.2.2.2.1
  apply depositWitness signedCall receipt terms kind member position position (traceSized _ _ _ _)
  · rw [← exactLeaf]
    exact (memberRoot member).symm
  · rw [← exactLeaf]
    exact fun _ _ _ => rfl
  · exact fun _ => shape

def initialPayment (i : Fin 3) := pay ⟨i.val,by omega⟩

theorem openingPosition : ∀ i, (initialPayment i).path.pos nodeDepth = coinOrigin.loc.position := by
  decide +kernel

theorem fundedAlternatives (i : Fin 3) :
    Funded exampleHash firstWindow (decoded 0).fp (initialPayment i)
      coinOrigin.loc (initialPayment i).path := by
  let j : Fin 5 := ⟨i.val,by omega⟩
  refine sameFunding (parsedExamples 0) (reportedExamples 0) (coinMembers j)
    (by decide +kernel) rfl ?_ ?_ (openingPosition i)
  · clear j
    revert i
    decide +kernel
  · have input : LeafRows exampleHash coin (payments j).trace coin.fingerprintRow
        coin.commitmentRow true := coinInputs j
    apply digestReported input.fingerprint
    clear input
    unfold Reports j
    revert i
    decide +kernel

theorem paymentOrigin :
    Funded exampleHash firstWindow (decoded 0).fp (pay 1) coinOrigin.loc (pay 1).path :=
  fundedAlternatives 1

def reserveWindow : Terms := { firstWindow with value := nodeReserve }

theorem dataFunding (b : Bool) :
    Funded exampleHash reserveWindow (decoded 2).fp (act b) dataOrigin.loc (act b).path := by
  have fields : LeafRows exampleHash data (disposition b).trace data.fingerprintRow
      data.commitmentRow false := by
    cases b
    · exact dataInputs false
    · exact dataInputs true
  have fingerprint : exampleHash (act b).input.fp = (decoded 2).fp := by
    have identity : (act b).input.fp =
        data.fingerprintTag ++ List.ofFn (bodyAt (disposition b).trace data.fingerprintRow data) := by
      cases b <;> rfl
    rw [identity]
    apply digestReported fields.fingerprint
    clear identity fields
    unfold Reports
    revert b
    decide +kernel
  exact sameFunding (parsedExamples 2) (reportedExamples 2) (dataMembers b)
    (by decide +kernel) (by cases b <;> rfl) (by cases b <;> decide +kernel)
    fingerprint (by clear fields fingerprint; revert b; decide +kernel)

def sameSalt (d : Deposit) (u : Use) :=
  ∀ i : Fin saltWidth, (d.salt i).val = u.input.body ⟨96+i.val,by have := i.isLt; unfold saltWidth at this; omega⟩

theorem saltsMatch :
    sameSalt (decoded 0) (pay 0) ∧ sameSalt (decoded 0) (pay 1) ∧
    sameSalt (decoded 0) (pay 2) ∧ ∀ b, sameSalt (decoded 2) (act b) := by
  unfold sameSalt
  decide +kernel

theorem previousSibling :
    (pay 3).path.sibling 0 = digestList coinOrigin.recorded ∧
    (pay 4).path.sibling 0 = digestList coinOrigin.recorded ∧
    ∀ b, (act b).path.sibling 0 = digestList dataPrior.recorded := by
  decide +kernel

end Samples

end Ghost.Opening
#print axioms Ghost.Opening.Samples.digestReported
#print axioms Ghost.Opening.Samples.sameFunding
#print axioms Ghost.Opening.Samples.paymentOrigin
#print axioms Ghost.Opening.Samples.dataFunding
#print axioms Ghost.Opening.Samples.saltsMatch
#print axioms Ghost.Opening.Samples.openingPosition
#print axioms Ghost.Opening.Samples.fundedAlternatives
#print axioms Ghost.Opening.Samples.previousSibling

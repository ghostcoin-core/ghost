import Outcomes
import Binding

namespace Ghost.Opening
namespace Samples

-- Kernel checks of the content and binding links on the captured events.
-- The function values on the exact Rust binding inputs remain explicit.
theorem exampleContent : ∀ b, DataFields (act b).packet (act b).witness := by
  unfold DataFields BindsBytes
  decide +kernel

theorem releaseContent :
    (act true).packet.content = (act false).packet.content ∧
    (act false).input.rule = (fun _ => 0) := by
  have a := dataContentMatches (u := act true) rfl (exampleContent true)
  have b := dataContentMatches (u := act false) rfl (exampleContent false)
  rw [alternatives.2.2] at a
  exact ⟨a.1.symm.trans b.1,b.2⟩

def Applied (K : Hash) (l : Layout) (u : Use) :=
  K (l.tag ++ List.ofFn (l.observed u.witness)) = u.packet.binding

theorem coinsBound {K : Hash} (i : Fin 5) (h : Applied K coinLayout (pay i)) :
    Bound K coinLayout (pay i).packet (pay i).witness := by
  constructor
  · clear h
    revert i
    decide +kernel
  · unfold Applied at h
    rw [h]
    clear h
    unfold Reports
    revert i
    decide +kernel
  · unfold Published
    clear h
    revert i
    decide +kernel

theorem actionsBound {K : Hash} (b : Bool) (h : Applied K dataLayout (act b)) :
    Bound K dataLayout (act b).packet (act b).witness := by
  constructor
  · clear h
    revert b
    decide +kernel
  · unfold Applied at h
    rw [h]
    clear h
    unfold Reports
    revert b
    decide +kernel
  · unfold Published
    clear h
    revert b
    decide +kernel

theorem alternativeBindings :
    (pay 0).packet.binding ≠ (pay 1).packet.binding ∧
    (pay 1).packet.binding ≠ (pay 2).packet.binding ∧
    (pay 0).packet.binding ≠ (pay 2).packet.binding ∧
    (act true).packet.binding ≠ (act false).packet.binding := by
  have diff {x y : Digest} (h : x 0 ≠ y 0) : x ≠ y := fun eq => h (congrFun eq 0)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply diff <;> decide +kernel

end Samples

end Ghost.Opening
#print axioms Ghost.Opening.Samples.exampleContent
#print axioms Ghost.Opening.Samples.releaseContent
#print axioms Ghost.Opening.Samples.coinsBound
#print axioms Ghost.Opening.Samples.actionsBound
#print axioms Ghost.Opening.Samples.alternativeBindings

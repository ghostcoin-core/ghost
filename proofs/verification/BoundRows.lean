import PathCases

namespace Ghost.Opening
namespace Samples

set_option maxHeartbeats 4000000

theorem compactBinding (s : Sample) (l : Layout) (u : Use) (p : Plan)
    (source : u.witness = s.trace)
    (dest : u.packet = s.packet p)
    (seen : Observed s l.start (l.tag.length + l.count) l.last)
    (msg : asKey (l.tag ++ List.ofFn (fun i : Fin l.count =>
      atOffset s l.start (l.tag.length + i.val))) = fragment s l.start (l.tag.length + l.count))
    (word : ∀ i, Sample.packed (lastBytes s l.last) i = (s.packet p).binding i) :
    Applied exampleHash l u := by
  have byteEq : l.observed s.trace =
      (fun i : Fin l.count => atOffset s l.start (l.tag.length + i.val)) :=
    funext (fun _ => blockByte _ _ _)
  rw [Applied,source,dest,byteEq,observedInput seen msg]
  exact funext word

theorem bindCoins (i : Fin 5) : Applied exampleHash coinLayout (pay i) := by
  apply compactBinding (payments i) _ _ coin rfl rfl
  all_goals revert i; try unfold Observed
  all_goals decide +kernel

theorem bindData (b : Bool) : Applied exampleHash dataLayout (act b) := by
  have h : (act b).packet = (disposition b).packet data := by cases b <;> rfl
  apply compactBinding (disposition b) _ _ data rfl h
  all_goals clear h; revert b; try unfold Observed
  all_goals decide +kernel

-- A single interpretation suffices for all the simultaneous checks.
theorem memberPackets :
    ∃ K, (∀ i, MemberRows K (pay i) ∧ OutputRows K (pay i) ∧
      Bound K coinLayout (pay i).packet (pay i).witness) ∧
      ∀ b, MemberRows K (act b) ∧ Bound K dataLayout (act b).packet (act b).witness ∧
        DataFields (act b).packet (act b).witness :=
  ⟨exampleHash,fun i => ⟨coinMembers i,coinOutputs i,coinsBound i (bindCoins i)⟩,
    fun b => ⟨dataMembers b,actionsBound b (bindData b),exampleContent b⟩⟩

end Samples

end Ghost.Opening
#print axioms Ghost.Opening.Samples.compactBinding
#print axioms Ghost.Opening.Samples.bindCoins
#print axioms Ghost.Opening.Samples.bindData
#print axioms Ghost.Opening.Samples.memberPackets

import Branch
import Outcomes

/- Reproduce the selected histories in the ordinary alternatives test.
   Only headers and events observed by these proofs are projected. The
   heights start at the shared commit. The root bytes are the synthetic
   CoinTreeRoot values at the corresponding block boundaries. -/
namespace Ghost.Opening
namespace Samples

def asDigest (n : Nat) : Digest := fun i =>
  ⟨digit n 32 i.val,Nat.mod_lt _ (by decide)⟩

def funded : List Block :=
  [⟨some (asDigest 0xc57e0837173274f96706e0f5336c990a544ea65916b11662f8a9e2e642e8474b),none,[.commit]⟩]

def payoutTip : List Block :=
  [⟨some (asDigest 0x50c2c0bbc8c671d73fd42a2c9f23fd6c36c6844298d7a854e81c6a65214f589c),none,[.attempt (pay 2)]⟩]

def claimTip : List Block :=
  [⟨some (asDigest 0xa942a32009647fad319662fc0fbc94668bbff0364a3e945190c543e2ed5fb3cb),none,[.attempt (pay 0)]⟩,
   ⟨some (asDigest 0xb0640ccda8a64a69b250002296294dbc0d2b54256f2df7648ec5c2b038dd8418),none,[.attempt (pay 3)]⟩]

def start : View := ⟨funded,some (rebuild funded)⟩
def firstView := start.replace funded [] payoutTip .incremental
def secondView := firstView.replace funded payoutTip claimTip .incremental

theorem startOK (K : Hash) : Checked K start := by
  refine ⟨fun _ h => (Option.some.inj h).symm,?_⟩
  simp [start,funded,Supported]

theorem takesPayment {K} (coinProofs : ∀ i, Verified K (pay i)) :
    Replacements K start firstView := by
  apply Replacements.step .start
  · exact ⟨rfl, by decide, fun _ => ⟨_,rfl⟩⟩
  · intro _
    refine ⟨?_,trivial⟩
    intro u h
    have eq : u = pay 2 := by simpa [payoutTip] using h
    subst u
    exact ⟨coinProofs _,by decide +kernel⟩

theorem takesReplacement {K} (coinProofs : ∀ i, Verified K (pay i)) :
    Replacements K start secondView := by
  apply Replacements.step (takesPayment coinProofs)
  · exact ⟨rfl,by decide, fun _ => ⟨_,rfl⟩⟩
  · intro _
    refine ⟨?_,?_,trivial⟩
    · intro u h
      have eq : u = pay 0 := by simpa [claimTip] using h
      subst u
      exact ⟨coinProofs _,by decide +kernel⟩
    · intro u h
      have eq : u = pay 3 := by simpa [claimTip] using h
      subst u
      exact ⟨coinProofs _,by decide +kernel⟩

theorem singlePaid {u : Use} (nz : u.win.slot.2 ≠ 0) :
    (replay blank [.commit,.attempt u]).2 = [u] := by
  simp at nz
  simp [replay, Entry.apply, Spend.markSpent, blank, nz]

theorem commitThen (xs : List Entry) : replay blank (.commit :: xs) = replay blank xs := by
  simp [replay, Entry.apply]

theorem observedReorg :
    (∃ K, Checked K firstView ∧ Checked K secondView ∧ Replacements K start secondView) ∧
    (firstView.result blank).2 = [pay 2] ∧
    (secondView.result blank).2 = [pay 0,pay 3] := by
  obtain ⟨K,coins,_⟩ := allReachable
  have first := checkedAlways (startOK K) (takesPayment coins)
  have steps := takesReplacement coins
  refine ⟨⟨K,first,checkedAlways (startOK K) steps,steps⟩,?_,?_⟩
  · unfold View.result
    have hs : events firstView.blocks = [.commit,.attempt (pay 2)] := rfl
    rw [hs]
    exact singlePaid (by decide +kernel)
  · unfold View.result
    have hs : events secondView.blocks = [.commit,.attempt (pay 0),.attempt (pay 3)] := rfl
    rw [hs,commitThen]
    exact changePaid.1

theorem droppedRoot :
    let q : Query :=
      ⟨.coinV2,asDigest 0x50c2c0bbc8c671d73fd42a2c9f23fd6c36c6844298d7a854e81c6a65214f589c⟩
    firstView.permits firstView.blocks [] q = true ∧
    secondView.permits secondView.blocks [] q = false ∧
    secondView.permits secondView.blocks [] (pay 3).query = true := by
  decide +kernel

end Samples

end Ghost.Opening
#print axioms Ghost.Opening.Samples.startOK
#print axioms Ghost.Opening.Samples.takesPayment
#print axioms Ghost.Opening.Samples.takesReplacement
#print axioms Ghost.Opening.Samples.observedReorg
#print axioms Ghost.Opening.Samples.droppedRoot
#print axioms Ghost.Opening.Samples.singlePaid
#print axioms Ghost.Opening.Samples.commitThen

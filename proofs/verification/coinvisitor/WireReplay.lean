import WirePayment

namespace Ghost.CoinVisitor
open CoinRecovery Recovery CoinAdmission

def retained (s : Session) (c : Chain) (bs : List InputBlock) :=
  bs.take (c.cut - s.saved.last.height)

variable {o : Inputs} {s : Session} {old c : Chain} {prior suffix : List InputBlock}
  {h : History} {made fresh : Snapshot} {t : Terms}

theorem retainedPackets (o : Inputs) (s : Session) (c : Chain) (bs : List InputBlock) :
    packets o (retained s c bs) = reusable s c (packets o bs) := List.map_take

theorem rawReplay (bounded : old.tip.height ≤ maxHeight) (current : c.tip.height ≤ maxHeight)
    (first : (restore o s old prior).2.success = true)
    (read : (restore o (restore o s old prior).1 c suffix).2 = .history h)
    (base : consistent c.selection s.saved.last)
    (known : ∀ b ∈ retained s old prior, consistent c.selection b.atBlock) :
    restore o (restore o s old prior).1 c suffix =
      restore o s c (retained s old prior ++ suffix) := by
  have stable : ∀ p ∈ reusable s old (packets o prior), consistent c.selection p.atBlock := by
    rw [← retainedPackets]
    intro p mem
    obtain ⟨b,inside,rfl⟩ := List.mem_map.mp mem
    exact known b inside
  have eq := twoScans bounded current first (accepted read) base stable
  unfold restore
  rw [show packets o (retained s old prior ++ suffix) =
    reusable s old (packets o prior) ++ packets o suffix from
    (List.map_append ..).trans (congrArg (· ++ packets o suffix) (retainedPackets ..))]
  exact eq

theorem seenAppend (o : Inputs) (before after : List InputBlock) (m : Nat) :
    Seen o (before ++ after) m ↔ Seen o before m ∨ Seen o after m := by
  simp only [Seen,List.mem_append,or_and_right,exists_or]

-- No condition on events found solely in the old, unretained suffix.
-- The caller must still supply a snapshot represented by the new history.
theorem afterReplacement (bounded : old.tip.height ≤ maxHeight) (current : c.tip.height ≤ maxHeight)
    (first : (restore o s old prior).2.success = true)
    (read : (restore o (restore o s old prior).1 c suffix).2 = .history h)
    (base : consistent c.selection s.saved.last)
    (known : ∀ b ∈ retained s old prior, consistent c.selection b.atBlock)
    (record : Represents fresh h) (terms : Terms) :
    (run (approval fresh terms)).error = none ↔
      spent s.saved.snapshot.progress.log fresh.coin.marker = false ∧
      ¬ Seen o (retained s old prior) fresh.coin.marker ∧
      ¬ Seen o suffix fresh.coin.marker ∧ OtherChecks fresh terms h := by
  rw [rawReplay bounded current first read base known] at read
  rw [authorizedAtTip current read record,seenAppend,not_or]
  simp only [and_assoc]

theorem blockedAtSubmission {r : Reply} {x : RevealEncoding.Coin}
    (current : c.tip.height ≤ maxHeight) (read : (restore o s c suffix).2 = .history h)
    (record : Represents fresh h) (used : Seen o suffix fresh.coin.marker)
    (tip : fresh.now.tip = fresh.recordTip) (chain : t.chain = fresh.recordChain)
    (wf : WellFormed r) (observed : x = handoff made fresh t r)
    (digest : Bytes → Bytes) (proof : Bytes) :
    run (approval fresh t) = ⟨some (.chain .spent),[]⟩ ∧
      ∀ bytes ticket, x.tracked digest proof ≠ .ok (bytes,ticket) :=
  replacementSpend read record ((seenAtTip current (accepted read)).mpr used)
    tip chain wf observed digest proof

#print axioms retainedPackets
#print axioms rawReplay
#print axioms seenAppend
#print axioms afterReplacement
#print axioms blockedAtSubmission

end Ghost.CoinVisitor

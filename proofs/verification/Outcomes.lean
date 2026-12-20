import Examples
import Change

namespace Ghost.Opening
namespace Samples

-- A function on four known messages for the existence proof. The
-- values are observed directly in both Rust crates. No behavior on
-- other messages is used in the proof.
def table : Hash := fun m =>
  if m = claimCase.tagged then Sample.packed claimCase.result else
  if m = claimChange.tagged then Sample.packed claimChange.result else
  if m = partChange.tagged then Sample.packed partChange.result else
  if m = releaseCase.tagged then Sample.packed releaseCase.result else
  fun _ => 0

theorem allReachable : ∃ K, (∀ i, Verified K (pay i)) ∧ ∀ b, Verified K (act b) := by
  refine ⟨table, ?_, ?_⟩
  · intro i
    apply checkedPayments
    unfold Sample.Matches
    funext j
    revert i j
    decide +kernel
  · intro b
    apply checkedData
    unfold Sample.Matches
    funext j
    revert b j
    decide +kernel

theorem equalInputs {a b : Input} (network : ∀ i, a.network i = b.network i)
    (kind : a.kind = b.kind) (body : ∀ i, a.body i = b.body i)
    (value : a.value = b.value) : a = b := by
  cases a
  cases b
  have hn := funext network
  have hb := funext body
  simp only [Input.mk.injEq]
  exact ⟨hn,kind,hb,value⟩

theorem alternatives :
    (pay 0).input = (pay 1).input ∧ (pay 0).input = (pay 2).input ∧
    (act true).input = (act false).input := by
  refine ⟨?_, ?_, ?_⟩ <;> apply equalInputs <;> decide +kernel

theorem charges :
    (pay 0).input.value = 10^18 ∧ (pay 0).packet.out = 0 ∧
    (pay 1).packet.out = 5*10^17 ∧
    (pay 2).packet.out + (pay 2).packet.fee = 10^18 ∧ (pay 2).change = 0 ∧
    (pay 0).change = (pay 3).input.value ∧ (pay 1).change = (pay 4).input.value ∧
    (pay 3).change = 0 ∧ (pay 4).change = 0 ∧
    0 < (pay 3).packet.out ∧ 0 < (pay 4).packet.out ∧
    (act true).packet.recipient ≠ 0 ∧ (act false).packet.recipient = 0 ∧
    (act true).input.value = nodeReserve := by decide +kernel

def blank : Spend.Store := fun _ => 0

theorem acceptsOnce {u v : Use} {s : Spend.Store} (same : u.win.slot = v.win.slot)
    (free : s u.win.slot = 0) (nz : u.win.slot.2 ≠ 0) :
    (replay s [.attempt u, .attempt v]).2 = [u] := by
  simp at nz free
  simp [replay, Entry.apply, Spend.markSpent, ←same, free, nz]

-- Each order is independently possible. Which branch wins is external.
theorem actualWins :
    (replay blank [.attempt (pay 0),.attempt (pay 2)]).2 = [pay 0] ∧
    (replay blank [.attempt (pay 2),.attempt (pay 0)]).2 = [pay 2] ∧
    (replay blank [.attempt (act true),.attempt (act false)]).2 = [act true] ∧
    (replay blank [.attempt (act false),.attempt (act true)]).2 = [act false] := by
  obtain ⟨_,coins,items⟩ := allReachable
  have coinSame := sameSlot (coins 0) (coins 2) alternatives.2.1
  have itemSame := sameSlot (items true) (items false) alternatives.2.2
  exact ⟨acceptsOnce coinSame rfl (by decide +kernel),
    acceptsOnce coinSame.symm rfl (by decide +kernel),
    acceptsOnce itemSame rfl (by decide +kernel),
    acceptsOnce itemSame.symm rfl (by decide +kernel)⟩

-- For each nonzero remainder the subsequent proof uses all the same
-- private bytes, the same value and the same chain. The earlier append
-- and the next commitment digest agree. Check the position as well.
def SpentChange (u v : Use) : Prop :=
  u.successor = v.input ∧ v.path.pos nodeDepth = 1 ∧
  Reports v.witness (coin.treeRow-1) (u.packet.digest nodeRemainder) ∧
  u.win.slot ≠ v.win.slot ∧ v.win.slot.2 ≠ 0

theorem exactChange :
    SpentChange (pay 0) (pay 3) ∧ SpentChange (pay 1) (pay 4) := by
  constructor <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try apply equalInputs
  all_goals try unfold Reports
  all_goals decide +kernel

theorem freshChange {u v : Use} (h : SpentChange u v) (nz : u.win.slot.2 ≠ 0) :
    (replay blank [.attempt u,.attempt v]).2 = [u,v] := by
  have different : v.win.slot ≠ u.win.slot := Ne.symm h.2.2.2.1
  have next := h.2.2.2.2
  simp at nz next
  simp [replay, Entry.apply, Spend.markSpent, blank, different, nz, next]

theorem changePaid :
    (replay blank [.attempt (pay 0),.attempt (pay 3)]).2 = [pay 0,pay 3] ∧
    (replay blank [.attempt (pay 1),.attempt (pay 4)]).2 = [pay 1,pay 4] :=
  ⟨freshChange exactChange.1 (by decide +kernel), freshChange exactChange.2 (by decide +kernel)⟩

-- Nonzero payout, fee and change on the same satisfying trace.
theorem positiveSpend :
    ∃ p t, Satisfies p t ∧ 0 < amount (published p 163) ∧
      0 < amount (hidden t 984) ∧ 0 < amount (published p 195) ∧
      amount (hidden t 120) = 10^18 := by
  obtain ⟨K,coins,_⟩ := allReachable
  have ok : CoinVerified K (partCase.packet coin) partCase.trace := coins 1
  exact ⟨_, _, ok.2.2, by decide +kernel⟩

-- The node's booked change belongs to a new slot. The same examples
-- satisfy the general hypotheses used by the retained-use proof.
theorem nonempty {u v : Use} {K} (a : Verified K u) (b : Verified K v)
    (same : u.input = v.input) (nz : u.win.slot.2 ≠ 0) :
    let events := [Entry.attempt u, Entry.attempt v]
    Sound K events ∧ Stable (u.input.slot K) blank events ∧
    uses u.input (replay blank events).2 = [u] := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false, Entry.attempt.injEq] at hw
    rcases hw with rfl | rfl
    · exact a
    · exact b
  · simp [Stable]
  · rw [acceptsOnce (sameSlot a b same) rfl nz]
    simp [uses]

theorem retainedExamples :
    ∃ K, (Sound K [.attempt (pay 0), .attempt (pay 1)] ∧
        Stable ((pay 0).input.slot K) blank [.attempt (pay 0), .attempt (pay 1)] ∧
        uses (pay 0).input (replay blank [.attempt (pay 0), .attempt (pay 1)]).2 = [pay 0]) ∧
      (Sound K [.attempt (act false), .attempt (act true)] ∧
        Stable ((act false).input.slot K) blank [.attempt (act false), .attempt (act true)] ∧
        uses (act false).input (replay blank [.attempt (act false), .attempt (act true)]).2 = [act false]) := by
  obtain ⟨K,coins,items⟩ := allReachable
  exact ⟨K,nonempty (coins 0) (coins 1) alternatives.1 (by decide +kernel),
    nonempty (items false) (items true) alternatives.2.2.symm (by decide +kernel)⟩

end Samples

end Ghost.Opening
#print axioms Ghost.Opening.Samples.allReachable
#print axioms Ghost.Opening.Samples.alternatives
#print axioms Ghost.Opening.Samples.charges
#print axioms Ghost.Opening.Samples.actualWins
#print axioms Ghost.Opening.Samples.exactChange
#print axioms Ghost.Opening.Samples.changePaid
#print axioms Ghost.Opening.Samples.positiveSpend
#print axioms Ghost.Opening.Samples.retainedExamples

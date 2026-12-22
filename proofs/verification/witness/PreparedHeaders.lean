import ConsistentHeads
import WorkChoice

namespace Ghost.Witness

/-- Events are headers the local worker actually accepted, never a
    downloaded but unchecked suffix. Cancellation discards the prefix.
    New observations, including a competing branch, may follow it. -/
def handOver (s : Best.Store) (start : Best.Path) (events : List Best.Event)
    (done : Nat) (keep : Bool) :=
  let n := if keep then min done prepareLimit else 0
  let warmed := Best.process s start (events.take n)
  Best.process s warmed (events.drop n)

/-- For the same ordered worker admissions, interrupting the short
    background check anywhere leaves exactly the foreground selection,
    even if a later event replaces the prepared branch. -/
theorem sameHandover (s : Best.Store) (start : Best.Path)
    (events : List Best.Event) (done : Nat) (keep : Bool) :
    handOver s start events done keep = Best.process s start events := by
  unfold handOver
  dsimp only
  rw [← Best.appendRun, List.take_append_drop]

def warmCount (gap : Nat) := if gap < window then min gap prepareLimit else 0

/-- Any handover of an admitted prefix is bounded. If the gap is too
    large to leave room for the payment, prepare no headers. -/
theorem earlyBound (gap n : Nat) (ok : n ≤ warmCount gap) :
    n ≤ 64 ∧ n ≤ gap ∧ (window ≤ gap → n = 0) ∧
    n + (gap - n) = gap := by
  unfold warmCount at ok
  split at ok
  · unfold prepareLimit at ok
    omega
  · omega

/-- Fresh readings and work at the time of submission. The height gap
    leaves at least one slot in the pinned window for the commit. -/
def canAsk (s : Best.Store) (chosen : Best.Path) (r : Report) (p : Pair)
    (time : Id → Nat) (d first last now : Nat) :=
  decide (r.top - s.start < window) && screen s chosen r p time d now &&
    reading r p time first last

/-- On a successful check no prior work advantage is lost. Both sources
    must still agree on the current local winner. The new observation
    has its own freshness and elapsed-time checks, independent of the
    length of key backup. -/
theorem freshHandover {s : Best.Store} {start : Best.Path} {events : List Best.Event}
    {done : Nat} {keep : Bool} {r : Report} {p : Pair}
    {time : Id → Nat} {d first last now : Nat}
    (initial : Best.Linked s start) (valid : Best.Valid s events)
    (ok : canAsk s (handOver s start events done keep) r p time d first last now = true) :
    r.top < s.start + window ∧
    (Best.process s start events).getLast? = some r.tip ∧
    (∀ e ∈ events, s.work e.id ≤ s.work r.tip) ∧
    p.left.origin ≠ p.right.origin ∧
    Attested p.left r.top r.tip ∧ Attested p.right r.top r.tip ∧
    first ≤ last ∧ last ≤ first + readSpan ∧ last ≤ time r.tip + publicAge ∧
    Timely (timeAt s r time d now) ∧
    s.work s.pin + minimum (timeAt s r time d now) ≤ s.work r.tip := by
  rw [sameHandover] at ok
  simp only [canAsk,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨gap,check⟩,observation⟩ := ok
  obtain ⟨_,_,_,_,_,tip,_⟩ := localTip check
  obtain ⟨_,apart,left,right,timing,work⟩ := screenExact.mp check
  have best := (Best.mostWork initial valid).2
  rw [Best.score, tip] at best
  simp only [reading,coherent,Bool.and_eq_true,decide_eq_true_eq] at observation
  obtain ⟨⟨⟨⟨order,duration,age,_⟩,_⟩,_⟩,_⟩ := observation
  exact ⟨by omega,tip,best,apart,left,right,order,duration,age,timing,work⟩

end Ghost.Witness

#print axioms Ghost.Witness.sameHandover
#print axioms Ghost.Witness.earlyBound
#print axioms Ghost.Witness.freshHandover

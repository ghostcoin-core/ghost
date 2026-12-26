import MarkerWrites
import Publish

namespace Ghost.MarkerSearch

open Ghost.History (Block Buffer Exit publish close)

theorem coldReady (r : Lists) (fuel cap : Nat) : Ready cold r fuel cap := by
  intro index active
  simp [bypass,cold] at active

def lookup (reuse : Bool) (h : Hint) (r : Lists) (fuel cap : Nat) :=
  if reuse then nextFree h r fuel cap else firstFree (allPoints r fuel cap) cap (maxHeight+1) 0

theorem lookupSame (reuse : Bool) (h : Hint) (r : Lists) (fuel cap : Nat)
    (word : typedLists r) (ok : Ready h r fuel cap) :
    lookup reuse h r fuel cap = nextFree h r fuel cap := by
  unfold lookup
  split
  · rfl
  · exact (sameNextFree _ _ _ _ word ok).1.symm

-- One projection per marker kind. A row records exactly the addresses
-- committed by that block in order. Empty blocks and blocks containing
-- records only of other kinds do not touch this projection.
inductive Replay (hits : Block → Nat) (fuel cap : Nat) (reuse : Bool) :
    Hint → Lists → List Block → List (List Address) → Hint → Lists → Prop where
  | done (h r) : Replay hits fuel cap reuse h r [] [] h r
  | other {h r b bs rows last after}
    (noneOfKind : hits b = 0)
    (rest : Replay hits fuel cap reuse h r bs rows last after) :
    Replay hits fuel cap reuse h r (b::bs) ([]::rows) last after
  | add {h r b bs rows last after n s}
    (width : b.number ≤ maxHeight)
    (records : hits b = n+1)
    (found : lookup reuse h r fuel cap = .slot s)
    (rest : Replay hits fuel cap reuse
      (remember s (placements cap s (n+1)))
      (applied r b.number (placements cap s (n+1))) bs rows last after) :
    Replay hits fuel cap reuse h r (b::bs) (placements cap s (n+1)::rows) last after

-- Use in either direction. Starting at the same store with any valid
-- hint, generate the very same rows and final store as a successful
-- run. The two final hints can differ when there were no such markers.
theorem replaySame {hits : Block → Nat} {fuel cap : Nat} {reuse : Bool}
    {h r bs rows last after}
    (run : Replay hits fuel cap reuse h r bs rows last after)
    (word : typedLists r) (ok : Ready h r fuel cap)
    (mode : Bool) (first : Hint) (valid : Ready first r fuel cap) :
    typedLists after ∧ Ready last after fuel cap ∧
    ∃ finish, Replay hits fuel cap mode first r bs rows finish after ∧ Ready finish after fuel cap := by
  induction run generalizing first with
  | done h r => exact ⟨word,ok,first,.done ..,valid⟩
  | other no _ ih =>
    obtain ⟨typed,ready,finish,tail,safe⟩ := ih word ok first valid
    exact ⟨typed,ready,finish,.other no tail,safe⟩
  | @add h r b bs rows last after n s width records found _ ih =>
    rw [lookupSame _ _ _ _ _ word ok] at found
    have same : lookup mode first r fuel cap = .slot s := by
      rw [lookupSame _ _ _ _ _ word valid,(sameNextFree _ _ _ _ word valid).1,
        ← (sameNextFree _ _ _ _ word ok).1,found]
    have nextOK := committed r h b.number fuel cap n s word ok found
    have typedNext := typedWrites r b.number (placements cap s (n+1)) word width
    obtain ⟨typed,ready,finish,tail,safe⟩ := ih typedNext nextOK _ nextOK
    exact ⟨typed,ready,finish,.add width records same tail,safe⟩

theorem emptyRange (hits : Block → Nat) (fuel cap : Nat) (mode : Bool)
    (h : Hint) (r : Lists) (b : Block) (noneOfKind : hits b = 0) :
    Replay hits fuel cap mode h r [b] [[]] h r :=
  .other noneOfKind (.done ..)

-- Failed writes never authorize a speculative hint. The prefix here is
-- the flattened set of successfully written batches of History.publish.
-- Retrying from that store, with a new local array, agrees with the
-- point search on every successfully replayable suffix and its next
-- lookup (including exhaustion and read failure).
theorem interrupted {hits : Block → Nat} {fuel cap : Nat}
    (before : List Block) (buffer : Buffer) (why : Exit) (budget : Nat)
    (failed : budget < (close buffer why).batches.length)
    {r rows h saved suffix more last after}
    (typed : typedLists r)
    (beforeFailure : Replay hits fuel cap true cold r ((close buffer why).batches.take budget).flatten rows h saved)
    (retry : Replay hits fuel cap false cold saved suffix more last after) :
    (publish before buffer why budget).status = .write ∧
    (publish before buffer why budget).rows =
      before ++ ((close buffer why).batches.take budget).flatten ∧
    nextFree cold saved fuel cap = nextFree h saved fuel cap ∧
    ∃ finish, Replay hits fuel cap true cold saved suffix more finish after ∧
      nextFree finish after fuel cap = firstFree (allPoints after fuel cap) cap (maxHeight+1) 0 := by
  obtain ⟨status,stored⟩ := Ghost.History.failedWrite before buffer why budget failed
  obtain ⟨durable,old,_⟩ := replaySame beforeFailure typed (coldReady _ _ _) false cold (coldReady _ _ _)
  obtain ⟨word,_,finish,run,valid⟩ := replaySame retry durable (coldReady _ _ _) true cold (coldReady _ _ _)
  exact ⟨status,stored,(sameNextFree _ _ _ _ durable (coldReady _ _ _)).1.trans
    (sameNextFree _ _ _ _ durable old).1.symm,finish,run,(sameNextFree _ _ _ _ word valid).1⟩

#print axioms coldReady
#print axioms lookupSame
#print axioms replaySame
#print axioms emptyRange
#print axioms interrupted

end Ghost.MarkerSearch

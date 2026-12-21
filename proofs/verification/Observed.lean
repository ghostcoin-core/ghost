import BoundCases
import Origin

/- The checked examples use one deterministic function for every
   observed marker, fingerprint, commitment, tree node, event and
   binding. This finite
   interpretation only witnesses reachability. The general results
   quantify over arbitrary digest functions. -/
namespace Ghost.Opening
namespace Samples

set_option maxHeartbeats 4000000

-- Use a high sentinel to distinguish different message lengths.
def asKey (msg : List Nat) := msg.foldr (fun b rest => b + 256 * rest) 1

def fragment (s : Sample) (row n : Nat) :=
  256^n + s.block row % 256^n

def lastBytes (s : Sample) (row : Nat) :=
  s.output row % 256^32

def observation (s : Sample) (row n last : Nat) :=
  (fragment s row n, lastBytes s last)

def leafEntries (s : Sample) (r : Nat) :=
  [observation s r 204 (r + rounds), observation s (r + 2*rounds) 91 (r + 2*rounds)]

def treeEntries (s : Sample) (p : Plan) :=
  List.ofFn (fun i : Fin treeDepth =>
    let r := levelRow p.treeRow i.val
    observation s r 89 r)

def bindingEntry (s : Sample) (l : Layout) :=
  observation s l.start (l.tag.length + l.count) l.last

def ordinaryEntries (p : Plan) (s : Sample) :=
  [(asKey s.tagged, s.result)] ++ leafEntries s p.fingerprintRow ++ treeEntries s p

def depositsObserved (s : DepositBytes) (k : Kind) :=
  let d := s.decode k
  [(asKey d.tag, s.topic),
   (asKey (depositFields k d.fp d.value), (s.logData >>> 64) % 256^32)]

def observations :=
  (List.ofFn payments).flatMap (fun s => ordinaryEntries coin s ++ leafEntries s changeFingerprint)
    ++ [releaseCase,revokeCase].flatMap (ordinaryEntries data)
    ++ (List.ofFn payments).map (fun s => bindingEntry s coinLayout)
    ++ [releaseCase,revokeCase].map (fun s => bindingEntry s dataLayout)
    ++ depositsObserved coinOrigin .coinV2
    ++ depositsObserved dataPrior .dataV2 ++ depositsObserved dataOrigin .dataV2

def exampleHash : Hash := fun msg => Sample.packed ((observations.lookup (asKey msg)).getD 0)

def Observed (s : Sample) (r n last : Nat) :=
  observations.lookup (fragment s r n) = some (lastBytes s last)

theorem observedInput {s r n last msg} (seen : Observed s r n last)
    (input : asKey msg = fragment s r n) :
    exampleHash msg = Sample.packed (lastBytes s last) := by
  unfold Observed at seen
  simp only [exampleHash,input,seen,Option.getD_some]

def LeafSeen (s : Sample) (r : Nat) :=
  Observed s r 204 (r + rounds) ∧ Observed s (r + 2*rounds) 91 (r + 2*rounds)

def LevelsSeen (s : Sample) (p : Plan) :=
  ∀ i : Fin treeDepth, Observed s (levelRow p.treeRow i.val) 89 (levelRow p.treeRow i.val)

theorem markerFits : (∀ i, (payments i).Matches exampleHash) ∧
    ∀ b, (disposition b).Matches exampleHash := by
  constructor
  · intro i
    apply congrArg Sample.packed
    revert i
    decide +kernel
  · intro b
    apply congrArg Sample.packed
    revert b
    decide +kernel

theorem coinObservations : ∀ i, LeafSeen (payments i) coin.fingerprintRow ∧
    LeafSeen (payments i) changeFingerprint ∧ LevelsSeen (payments i) coin := by
  unfold LevelsSeen LeafSeen Observed
  decide +kernel

theorem dataObservations : ∀ b,
    LeafSeen (disposition b) data.fingerprintRow ∧ LevelsSeen (disposition b) data := by
  unfold LevelsSeen LeafSeen Observed
  decide +kernel

theorem checkedRows : (∀ i, Verified exampleHash (pay i)) ∧
    ∀ b, Verified exampleHash (act b) :=
  ⟨fun i => checkedPayments i (markerFits.1 i),
   fun b => checkedData b (markerFits.2 b)⟩

end Samples

end Ghost.Opening
#print axioms Ghost.Opening.Samples.markerFits
#print axioms Ghost.Opening.Samples.coinObservations
#print axioms Ghost.Opening.Samples.dataObservations
#print axioms Ghost.Opening.Samples.checkedRows

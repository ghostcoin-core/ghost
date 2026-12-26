import CoinRefresh

namespace Ghost.CoinRecovery
open Ghost.Recovery

-- Erase only local decryption and recomputation outcomes. All external
-- observations, including receipt and root checks, remain unchanged.
def publicRow (r : Record) := { r with attempts := ⟨.unrelated,false,.unrelated⟩ }

def publicPacket (b : Packet) := { b with records := b.records.map publicRow }

theorem recordIndependence (h : Nat) (s : Progress) (rs : List Record) :
    recordsCheck h s (rs.map publicRow) = recordsCheck h s rs ∧
      applyRecords h s (rs.map publicRow) = applyRecords h s rs := by
  induction rs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    have step : advance s h (publicRow r) = advance s h r := rfl
    have guard : recordCheck s h (publicRow r) = recordCheck s h r := rfl
    simp only [List.map_cons,recordsCheck,step,guard,(ih _).1]
    exact ⟨trivial,(ih _).2⟩

theorem packetIndependence (c : Chain) (v : Boundary) (s : Progress) (b : Packet) :
    gate c v s (publicPacket b) = gate c v s b ∧
      nextProgress s (publicPacket b) = nextProgress s b := by
  simp only [publicPacket,gate,nextProgress,(recordIndependence ..).1,(recordIndependence ..).2]
  exact ⟨trivial,rfl⟩

theorem publicIndependence (c : Chain) (v : Boundary) (s : Progress) (bs : List Packet) :
    publicCheck c v s (bs.map publicPacket) = publicCheck c v s bs := by
  suffices e : diagnose c v s (bs.map publicPacket) = diagnose c v s bs by
    simp only [publicCheck,e]
  induction bs generalizing v s with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,diagnose,(packetIndependence ..).1,(packetIndependence c v s b).2,ih]
    rfl

def reads (s : Session) (c : Chain) (bs : List Packet) : Nat :=
  match (refresh s c bs).2 with
  | .failed e => e.consumed
  | .history _ => bs.length

theorem readsExact (s : Session) (c : Chain) (bs : List Packet) :
    reads s c bs = if eligible s c then
        ((publicCheck c s.saved.last s.saved.snapshot.progress bs).map Failure.consumed).getD bs.length
      else 0 := by
  cases ready : eligible s c <;>
    cases check : publicCheck c s.saved.last s.saved.snapshot.progress bs <;>
    cases conflict : (trial s c bs).live.data.book.conflict <;>
      simp [reads,refresh,rejection,ready,check,conflict]

theorem sameReadCount {s t : Session} {c : Chain} {xs ys : List Packet}
    (network : s.network = t.network) (prior : s.saved.last = t.saved.last)
    (state : s.saved.snapshot.progress = t.saved.snapshot.progress)
    (external : xs.map publicPacket = ys.map publicPacket) :
    reads s c xs = reads t c ys := by
  have len : xs.length = ys.length := by simpa using congrArg List.length external
  rw [readsExact,readsExact,← publicIndependence c _ _ xs,← publicIndependence c _ _ ys,
      state,prior,external,len]
  simp only [eligible,network,prior]

end Ghost.CoinRecovery

#print axioms Ghost.CoinRecovery.recordIndependence
#print axioms Ghost.CoinRecovery.packetIndependence
#print axioms Ghost.CoinRecovery.publicIndependence
#print axioms Ghost.CoinRecovery.readsExact
#print axioms Ghost.CoinRecovery.sameReadCount

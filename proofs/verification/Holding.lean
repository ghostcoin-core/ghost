import Index
import Identity

/- Connect the private marker of a data holding to its indexed interval.
   Verification of a statement does not by itself authenticate the
   verifier's view of the chain or the freshness of a challenge. -/
namespace Ghost.Opening

def heldInput (x : Packet) (t : Trace) : Input :=
  ⟨x.network, .dataV2, fingerprint hold t, reserve⟩

def atMarker (t : Trace) := linkAt t intervalRow markerByte
def lowKey (t : Trace) := linkAt t absenceRow lowValue
def highKey (t : Trace) := linkAt t absenceRow highValue
def lowBits (t : Trace) (i : Nat) := t intervalRow (lowBorrow+i)
def highBits (t : Trace) (i : Nat) := t intervalRow (highBorrow+i)
def lastFlag (t : Trace) := t intervalRow zeroNext

theorem intervalFormat :
    intervalDepth = setDepth ∧ setDepth = 40 ∧ indexBytes = 5 ∧
    absenceTag = nodeInterval ∧ intervalNodeTag = nodeIntervalTree ∧
    intervalRow = hold.markerRow + rounds - 1 ∧ absenceRow = intervalRow + 1 ∧
    lowValue = absenceTag.length ∧ highValue = lowValue + 32 ∧
    highValue + 32 + indexBytes < blockBytes ∧ absenceOutput = 79 ∧
    markerByte = 0 ∧ lowDifference = 32 ∧ highDifference = 68 ∧
    lowBorrow = blockBase + 512 ∧ highBorrow = blockBase + 800 ∧
    zeroNext = blockBase + 832 := by decide +kernel

structure IntervalRows (K : Hash) (t : Trace) : Prop where
  carries : Carries hold t
  evaluated : Evaluated K hold t
  marker : ∀ j, pairLE (atMarker t) j % modulus = digestRow hold t j
  low : Difference (lowKey t) (atMarker t) (linkAt t intervalRow lowDifference) (lowBits t)
  high : Difference (atMarker t) (highKey t) (linkAt t intervalRow highDifference) (highBits t)
  first : lowBits t 0 % modulus = 1
  flag : lastFlag t < modulus ∧ bit (lastFlag t)
  sum : (lastFlag t * byteSum (highKey t) 32) % modulus = 0
  upper : ((1 + modulus - lastFlag t) * (1 + modulus - highBits t 0)) % modulus = 0

theorem privateMarker {K t} (h : IntervalRows K t) :
    amount (atMarker t) = amount (digestNat (markerOf K data (fingerprint hold t))) := by
  have bound := digestBound (markerOf K hold (fingerprint hold t))
  exact readEqual 32 (unpack h.low.right bound (fun j =>
    (h.marker j).trans (sameDigest holdFits h.carries h.evaluated j)))

theorem privateGap {K t} (h : IntervalRows K t) :
    Gap (amount (lowKey t)) (amount (digestNat (markerOf K data (fingerprint hold t))))
      (amount (highKey t)) := by
  rw [←privateMarker h]
  exact between h.low h.high h.first h.flag h.sum h.upper

def Packet.contextDigest (x : Packet) (base : Nat) : Digest := fun i => x.context (base + i.val)

theorem contextOutput {x : Packet} {dst base t last d}
    (r : Routes holdRoute dst 32 (contextAt base))
    (out : Published t last (x.publicAt holdRoute) dst) (rep : Reports t last d) :
    x.contextDigest base = d := by
  have mapped (i : Fin 32) :
      x.publicAt holdRoute (dst+i.val) = (x.context (base+i.val)).val := by
    rw [Packet.publicAt, r i]
    rfl
  have bounded : Bytes32 (published (x.publicAt holdRoute) dst) := by
    intro i hi
    exact lt_of_eq_of_lt (mapped ⟨i,hi⟩) (x.context (base+i)).isLt
  have eq := unpack bounded (digestBound d) (fun j => (out j).trans (rep j))
  funext i
  apply Fin.ext
  have h := (mapped i).symm.trans (eq i.val i.isLt)
  simpa only [Packet.contextDigest, digestNat, dif_pos i.isLt] using h

def intervalMessage (t : Trace) :=
  absenceTag ++ vector (lowKey t) ++ vector (highKey t) ++
    List.ofFn (fun i : Fin 5 => readBlock t absenceRow (highValue + 32 + i.val))

def holdPath (t : Trace) := tracePath hold.treeTag t hold.treeRow
def setPath (t : Trace) := tracePath intervalNodeTag t (absenceRow + rounds)

structure Holding (K : Hash) (x : Packet) (t : Trace) : Prop where
  opening : LeafRows K hold t hold.fingerprintRow hold.commitmentRow false
  membership : TreeRows K hold.treeTag t hold.treeRow treeDepth
  root : Published t (levelRow hold.treeRow treeDepth - 1) (x.publicAt holdRoute) hold.rootOutput
  interval : IntervalRows K t
  cell : Reports t (absenceRow + rounds - 1) (K (intervalMessage t))
  lookup : TreeRows K intervalNodeTag t (absenceRow+rounds) intervalDepth
  setRoot : Published t (levelRow (absenceRow+rounds) intervalDepth - 1)
    (x.publicAt holdRoute) absenceOutput

theorem authenticatedInputs {K x t} (h : Holding K x t) :
    x.contextDigest 0 = (holdPath t).fold K nodeDataTree ((heldInput x t).commitment K) nodeDepth ∧
    x.contextDigest 32 = (setPath t).fold K nodeIntervalTree (K (intervalMessage t)) setDepth := by
  have leaf := dataLeaf (Or.inr rfl) h.opening
  exact ⟨contextOutput holdRootRoute h.root (traceRoot h.membership leaf),
    contextOutput holdSetRoute h.setRoot (traceRoot h.lookup h.cell)⟩

def indexWord (v : Nat) := List.ofFn (fun i : Fin 5 => digit v 5 i.val)
def entryMessage (c : Cell) :=
  nodeInterval ++ encoded c.key ++ encoded c.next ++ indexWord c.nextIndex

theorem recoverInterval {K t} {c : Cell} (h : IntervalRows K t)
    (left : c.key < 256^32) (right : c.next < 256^32)
    (same : intervalMessage t = entryMessage c) :
    amount (lowKey t) = c.key ∧ amount (highKey t) = c.next := by
  have lengths (w : Word) : (vector w).length = 32 := List.length_ofFn
  have tags : absenceTag = nodeInterval := by decide +kernel
  unfold intervalMessage entryMessage at same
  rw [tags] at same
  have keys := List.append_inj_left same (by simp only [encoded, List.length_append, lengths])
  have split := List.append_inj keys (by simp only [encoded, List.length_append, lengths])
  have a := List.append_cancel_left split.1
  have b := split.2
  rw [←recode h.low.left] at a
  rw [←recode h.high.right] at b
  exact ⟨sameAmount (byteBound h.low.left _ (Nat.le_refl _)) left a,
    sameAmount (byteBound h.high.right _ (Nat.le_refl _)) right b⟩

def indexedMessage (ix : Index) (path : Path) :=
  match ix (path.pos setDepth) with
  | some c => entryMessage c
  | none => nodeEmpty

-- The verifier supplies the current root. The index at this tip must
-- authenticate the leaf at the position opened by the proof. Its bytes
-- are recovered by comparing paths, never by trusting a claimed marker.
structure CurrentIndex (K : Hash) (x : Packet) (t : Trace)
    (s : Spend.Store) (ix : Index) (path : Path) : Prop where
  history : Indexed Spend.dataAccount s ix
  bounds : ∀ c, ix (path.pos setDepth) = some c → c.key < 256^32 ∧ c.next < 256^32
  position : (setPath t).pos setDepth = path.pos setDepth
  lengths : Sized path setDepth
  trusted : path.fold K nodeIntervalTree (K (indexedMessage ix path)) setDepth = x.contextDigest 32
  parents : PathBinding K nodeIntervalTree setDepth (setPath t) path
    (K (intervalMessage t)) (K (indexedMessage ix path))
  leaf : Agrees K (intervalMessage t) (indexedMessage ix path)

theorem holdingUnspent {K x t s ix path} (proof : Holding K x t)
    (current : CurrentIndex K x t s ix path) :
    s ((heldInput x t).slot K) = 0 ∧
    ¬ ∃ extra, Stored ix (amount (digestNat (markerOf K data (fingerprint hold t)))) extra := by
  have root := (authenticatedInputs proof).2.symm.trans current.trusted.symm
  have leaf := equalLeaf (traceSized _ _ _ _) current.lengths current.parents current.position root
  have same := current.leaf leaf
  unfold indexedMessage at same
  split at same
  next c present =>
    have bounds := current.bounds c present
    obtain ⟨left,right⟩ := recoverInterval proof.interval bounds.1 bounds.2 same
    have interval := privateGap proof.interval
    rw [left,right] at interval
    have small := byteBound (digestBound (markerOf K data (fingerprint hold t))) 32 (Nat.le_refl _)
    have key : positive (amount (digestNat (markerOf K data (fingerprint hold t)))) :=
      ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) interval.1, small⟩
    exact absenceExcludesSpend current.history key ⟨c,present,interval⟩
  next =>
    have impossible := congrArg List.length same
    simp only [intervalMessage, vector, List.length_append, List.length_ofFn,
      show absenceTag.length = 30 by decide, show nodeEmpty.length = 20 by decide] at impossible
    contradiction

theorem holdingDoesNotSpend (s : Spend.Store) (x : Packet) :
    replay s [.holding x] = (s, []) := rfl

theorem staleAfterUse {K x t} {s : Spend.Store} {ix path} {u : Use} (proof : Holding K x t)
    (checked : Verified K u) (same : u.input = heldInput x t)
    (spent : s u.win.slot ≠ 0) :
    ¬ CurrentIndex K x t s ix path := by
  intro current
  rw [charged checked, same] at spent
  exact spent (holdingUnspent proof current).1

-- Successful release and revocation log different purposes even though
-- they close the same right. The receipt identifies the party, and the
-- statement binds its fingerprint. It does not supply the underlying data.
def DataLog (x : Packet) := (x.byte nodePurpose, x.recipient, x.marker)

theorem dataEffects {K x y tx ty}
    (r : Verified K ⟨.release,x,tx⟩) (v : Verified K ⟨.revoke,y,ty⟩)
    (same : Use.input ⟨.release,x,tx⟩ = Use.input ⟨.revoke,y,ty⟩) :
    x.marker = y.marker ∧ DataLog x ≠ DataLog y ∧
    x.publicAt dataRoute 46 = proofRelease ∧ y.publicAt dataRoute 46 = proofRevoke ∧
    x.publicAt dataRoute 46 ≠ y.publicAt dataRoute 46 := by
  have eq : x.marker = y.marker := congrArg Prod.snd (sameSlot r v same)
  have re := releasePurpose (x := x) r.2.1
  have rv := revokePurpose (x := y) v.2.1
  refine ⟨eq, ?_, re, rv, ?_⟩
  · intro he
    have bad : x.byte nodePurpose = y.byte nodePurpose := congrArg Prod.fst he
    rw [r.2.1, v.2.1] at bad
    contradiction
  · rw [re,rv]; decide

theorem retainedSpent {K s es} {u : Use} (ok : Sound K es)
    (stable : Stable (u.input.slot K) s es) (retained : u ∈ (replay s es).2) :
    (replay s es).1 (u.input.slot K) ≠ 0 := by
  apply Spend.recordedOccupied (recorded stable)
  exact List.mem_map.mpr ⟨u.win, List.mem_map.mpr ⟨u,retained,rfl⟩, charged (verifiedWin ok retained)⟩

theorem noHoldAfterRetainedUse {K s es x t ix path} {u : Use} (ok : Sound K es)
    (stable : Stable (u.input.slot K) s es) (retained : u ∈ (replay s es).2)
    (same : u.input = heldInput x t) (proof : Holding K x t) :
    ¬ CurrentIndex K x t (replay s es).1 ix path := by
  intro current
  have spent := retainedSpent ok stable retained
  rw [same] at spent
  exact spent (holdingUnspent proof current).1

end Ghost.Opening
#print axioms Ghost.Opening.intervalFormat
#print axioms Ghost.Opening.privateMarker
#print axioms Ghost.Opening.privateGap
#print axioms Ghost.Opening.authenticatedInputs
#print axioms Ghost.Opening.recoverInterval
#print axioms Ghost.Opening.holdingUnspent
#print axioms Ghost.Opening.holdingDoesNotSpend
#print axioms Ghost.Opening.staleAfterUse
#print axioms Ghost.Opening.dataEffects
#print axioms Ghost.Opening.retainedSpent
#print axioms Ghost.Opening.noHoldAfterRetainedUse

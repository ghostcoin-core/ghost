import ProofRoute
import FrameBinding
import Change

namespace Ghost.Grouped
open Opening

def packet (x : Packet) := Frame.embedded .payment coinLayout x
def digest (x : Packet) := List.ofFn fun i : Fin 32 => (x.binding i).val
def body (x : Packet) := RootWire.coinBody (packet x) (digest x)

theorem width (x : Packet) : (body x).length = RootWire.width .bundle :=
  RootWire.coinBytes (Frame.embeddedBytes (Frame.coinSource x)).1 rfl (by simp [digest])

variable {x y : Packet}

theorem parts (same : body x = body y) :
    packet x = packet y ∧ x.binding = y.binding := by
  obtain ⟨eq,h⟩ := RootWire.coinFields (x := digest x) (y := digest y)
    (Frame.embeddedBytes (Frame.coinSource x)).1 (Frame.embeddedBytes (Frame.coinSource y)).1
    rfl rfl same
  refine ⟨eq,?_⟩
  funext i
  exact Fin.ext (congrFun (vectorInjective h) i)

theorem sameMessage (h : body x = body y) : coinLayout.message x = coinLayout.message y :=
  (Frame.embeddedBytes (Frame.coinSource x)).2.symm.trans
    ((congrArg Frame.message (parts h).1).trans (Frame.embeddedBytes (Frame.coinSource y)).2)

theorem samePayment (same : body x = body y) :
    x.network = y.network ∧ x.digest nodeRoot = y.digest nodeRoot ∧
    x.digest nodeMarker = y.digest nodeMarker ∧
    x.digest nodeRemainder = y.digest nodeRemainder ∧
    x.recipient = y.recipient ∧ x.out = y.out ∧ x.fee = y.fee ∧
    (∀ i : Fin 380, x.byte (nodeNote+i.val) = y.byte (nodeNote+i.val)) ∧
    (∀ i : Fin 16, x.byte (nodeRemainderTag+i.val) = y.byte (nodeRemainderTag+i.val)) := by
  have h : coinLayout.fields x = coinLayout.fields y :=
    vectorInjective (List.append_cancel_left (sameMessage same))
  exact ⟨sameNetwork h coinChainRoute coinGenesisRoute (by decide),
    sameDigestField h coinRootRoute (by decide), sameDigestField h coinMarkerRoute (by decide),
    sameDigestField h coinRemainderRoute (by decide),
    sameField h coinRecipientRoute (by decide), sameField h coinOutRoute (by decide),
    sameField h coinFeeRoute (by decide), via h coinNoteRoute (by decide),
    via h coinTagRoute (by decide)⟩

def checkedRow (K : Opening.Hash) (r : List Nat) :=
  ∃ u, OutputRows K u ∧ Bound K coinLayout u.packet u.witness ∧ body u.packet = r

def realizes (K : Opening.Hash) (x : Packet) (u : Use) :=
  OutputRows K u ∧ body u.packet = body x ∧ x.binding = K (coinLayout.message x) ∧
  u.packet.network = x.network ∧ u.packet.digest nodeMarker = x.digest nodeMarker ∧
  u.packet.recipient = x.recipient ∧ u.packet.out = x.out ∧ u.packet.fee = x.fee ∧
  x.digest nodeRemainder = u.successor.commitment K ∧
  u.input.value = x.out + u.successor.value + x.fee

theorem rowConservation {K} (ok : checkedRow K (body x)) : ∃ u, realizes K x u := by
  obtain ⟨u,rows,checked,eq⟩ := ok
  obtain ⟨net,_,marker,change,toAddr,out,fee,_⟩ := samePayment eq
  obtain ⟨next,value⟩ := actualChange rows
  refine ⟨u,rows,eq,?_,net,marker,toAddr,out,fee,change.symm.trans next,?_⟩
  · rw [← (parts eq).2, ← sameMessage eq]
    exact bindingDigest bindingFormat.1 checked
  · rw [coinStep rows,out,value,fee]

end Ghost.Grouped

#print axioms Ghost.Grouped.width
#print axioms Ghost.Grouped.parts
#print axioms Ghost.Grouped.sameMessage
#print axioms Ghost.Grouped.samePayment
#print axioms Ghost.Grouped.rowConservation

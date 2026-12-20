import Opening
import NodeWire

/- Compose the checked Go decoder and encoder with the Rust decoder
   and statement builder. A source names an individual byte before any
   proof verification. The final digest occupies its own binding port. -/
namespace Ghost.Opening

def parameter (version i : Nat) : Source :=
  if i < 8 then .network i
  else if i < 9 then .constant (version / 256)
  else if i < 10 then .constant (version % 256)
  else if i < 42 then .network (i - 2)
  else .missing

def connect (version : Nat) (arg : Nat → Source) : Port → Source
  | .parameter i => parameter version i
  | .argument i => arg i
  | .constant v => .constant v
  | .binding i => .binding i

def coinRoute (i : Nat) := connect coinVersion coinArgument (coinPort i)
def dataRoute (i : Nat) := connect dataVersion dataArgument (dataPort i)
def holdRoute (i : Nat) := connect dataVersion holdArgument (holdPort i)

-- Verify positions independently of the values at those positions.
-- This includes every byte of each variable field and the fixed tags.
def Routes (route : Nat → Source) (offset n : Nat) (source : Nat → Source) : Prop :=
  ∀ i : Fin n, route (offset + i.val) = source i.val

def raw (base i : Nat) := Source.envelope (base + i)
def contextAt (base i : Nat) := Source.contextByte (base + i)

theorem framing :
    nodeMarker = 11 ∧ sizeMarker = 32 ∧ nodeRoot = 43 ∧ sizeRoot = 32 ∧
    nodeRemainder = 75 ∧ sizeRemainder = 32 ∧ nodeRecipient = 107 ∧ sizeRecipient = 20 ∧
    nodeOut = 127 ∧ sizeOut = 32 ∧ nodeFee = 159 ∧ sizeFee = 32 ∧
    nodeNote = nodeProof + sizeProof ∧ nodeRemainderTag = nodeNote + sizeNote ∧
    nodeRemainderTag + sizeRemainderTag = coinLength ∧ nodeCf + 32 ≤ dataLength ∧
    nodePurpose = nodeRemainder + 31 ∧ nodeVersion = 1 ∧ nodeChain = 3 ∧
    coinVersion = 2 ∧ dataVersion = 1 ∧ coinType = 80 ∧ dataType = 81 ∧
    nodeReserve = reserve ∧ nodeRelease = 1 ∧ nodeRevoke = 2 ∧
    proofRelease = 2 ∧ proofRevoke = 3 ∧
    coinSize = 576 ∧ dataSize = 193 ∧ holdSize = 162 ∧
    coin.publicSize = 655 ∧ data.publicSize = 271 ∧ hold.publicSize = 239 ∧
    coin.markerOutput = some 79 ∧ data.markerOutput = some 79 ∧ hold.markerOutput = none ∧
    coin.rootOutput = 47 ∧ data.rootOutput = 47 ∧ hold.rootOutput = 47 :=
  by decide +kernel

theorem coinChainRoute : Routes coinRoute 0 8 Source.network :=
  by unfold Routes; decide +kernel

theorem coinGenesisRoute : Routes coinRoute 10 32 (fun i => .network (8+i)) :=
  by unfold Routes; decide +kernel

theorem coinRootRoute : Routes coinRoute 47 32 (raw nodeRoot) :=
  by unfold Routes; decide +kernel

theorem coinMarkerRoute : Routes coinRoute 79 32 (raw nodeMarker) :=
  by unfold Routes; decide +kernel

theorem coinRemainderRoute : Routes coinRoute 111 32 (raw nodeRemainder) :=
  by unfold Routes; decide +kernel

theorem coinRecipientRoute : Routes coinRoute 143 20 (raw nodeRecipient) :=
  by unfold Routes; decide +kernel

theorem coinOutRoute : Routes coinRoute 163 32 (raw nodeOut) :=
  by unfold Routes; decide +kernel

theorem coinFeeRoute : Routes coinRoute 195 32 (raw nodeFee) :=
  by unfold Routes; decide +kernel

theorem coinNoteRoute : Routes coinRoute 227 380 (raw nodeNote) :=
  by unfold Routes; decide +kernel

theorem coinTagRoute : Routes coinRoute 607 16 (raw nodeRemainderTag) :=
  by unfold Routes; decide +kernel

theorem coinBindingRoute : Routes coinRoute 623 32 Source.binding :=
  by unfold Routes; decide +kernel

theorem dataChainRoute : Routes dataRoute 0 8 Source.network :=
  by unfold Routes; decide +kernel

theorem dataGenesisRoute : Routes dataRoute 10 32 (fun i => .network (8+i)) :=
  by unfold Routes; decide +kernel

theorem dataRootRoute : Routes dataRoute 47 32 (raw nodeRoot) :=
  by unfold Routes; decide +kernel

theorem dataMarkerRoute : Routes dataRoute 79 32 (raw nodeMarker) :=
  by unfold Routes; decide +kernel

theorem dataPaddingRoute : Routes dataRoute 111 12 (fun _ => .constant 0) :=
  by unfold Routes; decide +kernel

theorem dataRecipientRoute : Routes dataRoute 123 20 (raw nodeRecipient) :=
  by unfold Routes; decide +kernel

theorem dataFeeRoute : Routes dataRoute 143 32 (raw nodeFee) :=
  by unfold Routes; decide +kernel

theorem dataRuleRoute : Routes dataRoute 175 32 (fun _ => .constant 0) :=
  by unfold Routes; decide +kernel

theorem dataCfRoute : Routes dataRoute 207 32 (raw nodeCf) :=
  by unfold Routes; decide +kernel

theorem dataBindingRoute : Routes dataRoute 239 32 Source.binding :=
  by unfold Routes; decide +kernel

theorem holdChainRoute : Routes holdRoute 0 8 Source.network :=
  by unfold Routes; decide +kernel

theorem holdGenesisRoute : Routes holdRoute 10 32 (fun i => .network (8+i)) :=
  by unfold Routes; decide +kernel

theorem holdRootRoute : Routes holdRoute 47 32 (contextAt 0) :=
  by unfold Routes; decide +kernel

theorem holdSetRoute : Routes holdRoute 79 32 (contextAt 32) :=
  by unfold Routes; decide +kernel

theorem holdVerifierRoute : Routes holdRoute 111 32 (contextAt 64) :=
  by unfold Routes; decide +kernel

theorem holdChallengeRoute : Routes holdRoute 143 32 (contextAt 96) :=
  by unfold Routes; decide +kernel

theorem holdCfRoute : Routes holdRoute 175 32 (contextAt 128) :=
  by unfold Routes; decide +kernel

theorem holdBindingRoute : Routes holdRoute 207 32 Source.binding :=
  by unfold Routes; decide +kernel

theorem headers :
    coinRoute 8 = .constant 0 ∧ coinRoute 9 = .constant 2 ∧
    dataRoute 8 = .constant 0 ∧ dataRoute 9 = .constant 1 ∧
    holdRoute 8 = .constant 0 ∧ holdRoute 9 = .constant 1 ∧
    coinRoute 42 = .constant 1 ∧ coinRoute 43 = .constant 2 ∧
    coinRoute 44 = .constant 2 ∧ coinRoute 45 = .constant 1 ∧ coinRoute 46 = .constant 1 ∧
    dataRoute 42 = .constant 2 ∧ dataRoute 43 = .constant 1 ∧
    dataRoute 44 = .constant 2 ∧ dataRoute 45 = .constant 2 ∧
    dataRoute 46 = .purpose nodePurpose ∧
    holdRoute 42 = .constant 3 ∧ holdRoute 43 = .constant 1 ∧
    holdRoute 44 = .constant 2 ∧ holdRoute 45 = .constant 2 ∧ holdRoute 46 = .constant 4 ∧
    holdArgument 0 = .constant 2 ∧ holdArgument 1 = .constant 2 :=
  by decide +kernel

abbrev Network := Fin 40 → Fin 256
abbrev Octets := Nat → Fin 256

-- Streams are read only at the checked offsets. An accepted envelope
-- has the length and header appropriate to its kind. Context and
-- binding are supplied by the holding caller and the verifier.
structure Packet where
  network : Network
  envelope : Octets
  context : Octets
  binding : Digest

def Packet.byte (x : Packet) (i : Nat) := (x.envelope i).val

def Packet.value (x : Packet) : Source → Nat
  | .envelope i => x.byte i
  | .contextByte i => (x.context i).val
  | .network i => if h : i < 40 then (x.network ⟨i,h⟩).val else 0
  | .purpose i => if x.byte i = nodeRevoke then proofRevoke else proofRelease
  | .constant v => v
  | .binding i => digestNat x.binding i
  | .missing => 0

def Packet.publicAt (x : Packet) (route : Nat → Source) : Word :=
  fun i => x.value (route i)

def Packet.digest (x : Packet) (base : Nat) : Digest := fun i => x.envelope (base + i.val)
def Packet.field (x : Packet) (base size : Nat) := readBE (published x.byte base) size
def Packet.marker (x : Packet) : Spend.Word := BitVec.ofNat 256 (x.field nodeMarker 32)
def Packet.out (x : Packet) := x.field nodeOut 32
def Packet.fee (x : Packet) := x.field nodeFee 32
def Packet.recipient (x : Packet) := x.field nodeRecipient 20

def Header (x : Packet) (typ version : Nat) : Prop :=
  x.byte 0 = typ ∧ x.field nodeVersion 2 = version ∧
  ∀ i : Fin 8, x.byte (nodeChain + i.val) = (x.network ⟨i.val, by omega⟩).val

theorem readField {route at' n base} (x : Packet) (r : Routes route at' n (raw base)) :
    readBE (published (x.publicAt route) at') n = x.field base n := by
  apply readEqual
  intro i hi
  have h := r ⟨i,hi⟩
  simp only [published, Packet.publicAt, show route (at' + i) = raw base i from h]
  rfl

theorem readSlice {route at' n base} (x : Packet) (r : Routes route at' n (raw base)) :
    ∀ i : Fin n, x.publicAt route (at' + i.val) = x.byte (base + i.val) := by
  intro i
  rw [Packet.publicAt, r i]
  rfl

theorem amountFields (x : Packet) :
    amount (published (x.publicAt coinRoute) 163) = x.out ∧
    amount (published (x.publicAt coinRoute) 195) = x.fee ∧
    readBE (published (x.publicAt coinRoute) 143) 20 = x.recipient ∧
    amount (published (x.publicAt dataRoute) 143) = x.fee ∧
    readBE (published (x.publicAt dataRoute) 123) 20 = x.recipient :=
  ⟨readField x coinOutRoute, readField x coinFeeRoute, readField x coinRecipientRoute,
   readField x dataFeeRoute, readField x dataRecipientRoute⟩

theorem connectMarker {K p t route} (ok : Fits p) (x : Packet)
    (r : Routes route 79 32 (raw nodeMarker))
    (verified : PublishedMarker K p t (x.publicAt route) 79) :
    x.marker = word (markerOf K p (fingerprint p t)) := by
  unfold Packet.marker word
  rw [←readField x r]
  exact congrArg (BitVec.ofNat 256) (readEqual 32 (verifiedMarker ok verified))

theorem releasePurpose {x : Packet} (h : x.byte nodePurpose = nodeRelease) :
    x.publicAt dataRoute 46 = proofRelease := by
  have r : dataRoute 46 = .purpose nodePurpose := by decide +kernel
  simp [Packet.publicAt, r, Packet.value, h, nodeRelease, nodeRevoke]

theorem revokePurpose {x : Packet} (h : x.byte nodePurpose = nodeRevoke) :
    x.publicAt dataRoute 46 = proofRevoke := by
  have r : dataRoute 46 = .purpose nodePurpose := by decide +kernel
  simp [Packet.publicAt, r, Packet.value, h]

end Ghost.Opening
#print axioms Ghost.Opening.framing
#print axioms Ghost.Opening.headers
#print axioms Ghost.Opening.amountFields
#print axioms Ghost.Opening.connectMarker
#print axioms Ghost.Opening.releasePurpose
#print axioms Ghost.Opening.revokePurpose

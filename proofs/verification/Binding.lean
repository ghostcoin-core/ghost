import Content

/- The C verifier rebuilds its own final binding digest from its
   parameters and statement. Its binding bytes are not a value supplied
   by the holder and are not the node's auxiliary BindingDigest field. -/
namespace Ghost.Opening

structure Layout where
  atByte : Nat → Source
  tag : List Nat
  start : Nat
  count : Nat
  last : Nat

def coinLayout : Layout := ⟨coinRoute, coinBindingTag, coinBindingRow, coinBindingLength, coinBindingEnd⟩
def dataLayout : Layout := ⟨dataRoute, dataBindingTag, dataBindingRow, dataBindingLength, dataBindingEnd⟩
def holdLayout : Layout := ⟨holdRoute, holdBindingTag, holdBindingRow, holdBindingLength, holdBindingEnd⟩

def limit : Source → Nat
  | .constant v => v
  | .missing => 256
  | .binding _ => 256
  | _ => 255

def Layout.fits (l : Layout) : Prop :=
  (∀ i : Fin l.count, limit (l.atByte i.val) < 256) ∧
  Routes l.atByte l.count 32 Source.binding ∧
  l.last + 1 = l.start + ((l.tag.length + l.count) / blockBytes + 1)*rounds

theorem bindingFormat :
    coinLayout.fits ∧ dataLayout.fits ∧ holdLayout.fits ∧
    coinBindingLength + 32 = coin.publicSize ∧
    dataBindingLength + 32 = data.publicSize ∧
    holdBindingLength + 32 = hold.publicSize ∧
    coinBindingEnd < coin.height ∧ dataBindingEnd < data.height ∧ holdBindingEnd < hold.height ∧
    coinBindingTag ≠ dataBindingTag ∧ coinBindingTag ≠ holdBindingTag ∧
    dataBindingTag ≠ holdBindingTag := by
  unfold Layout.fits Routes
  decide +kernel

theorem limitValue {src : Source} (x : Packet) (bound : limit src < 256) :
    x.value src < 256 := by
  cases src with
  | envelope i => exact (x.envelope i).isLt
  | contextByte i => exact (x.context i).isLt
  | network i =>
    rw [Packet.value]
    split
    next hi => exact (x.network ⟨i,hi⟩).isLt
    next => decide
  | constant => exact bound
  | purpose =>
    rw [Packet.value]
    split <;> decide
  | binding | missing => exact False.elim (Nat.lt_irrefl 256 bound)

def Layout.fields (l : Layout) (x : Packet) : Bytes l.count :=
  fun i => x.publicAt l.atByte i.val

def Layout.message (l : Layout) (x : Packet) := l.tag ++ List.ofFn (l.fields x)

def Layout.observed (l : Layout) (t : Trace) : Bytes l.count :=
  fun i => readBlock t l.start (l.tag.length + i.val)

structure Bound (K : Hash) (l : Layout) (x : Packet) (t : Trace) : Prop where
  input : ∀ i, l.observed t i = l.fields x i % modulus
  evaluated : Reports t l.last (K (l.tag ++ List.ofFn (l.observed t)))
  output : Published t l.last (x.publicAt l.atByte) l.count

theorem bindingDigest {K l x t} (fits : Layout.fits l) (h : Bound K l x t) :
    x.binding = K (l.message x) := by
  have source : l.observed t = l.fields x := by
    funext i
    rw [h.input i]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (limitValue x (fits.1 i)) (by decide))
  have evaluation := h.evaluated
  rw [source] at evaluation
  have mapped : ∀ i < 32, x.publicAt l.atByte (l.count+i) = digestNat x.binding i := by
    intro i hi
    rw [Packet.publicAt, show l.atByte (l.count+i) = .binding i from fits.2.1 ⟨i,hi⟩]
    rfl
  have small : Bytes32 (published (x.publicAt l.atByte) l.count) := by
    intro i hi
    exact lt_of_eq_of_lt (mapped i hi) (digestBound _ i hi)
  have matchDigest := unpack small (digestBound _) (fun j => (h.output j).trans (evaluation j))
  apply digestEq
  apply vectorEq
  intro i hi
  exact (mapped i hi).symm.trans (matchDigest i hi)

theorem fieldsAgree {K l x y t u} (fits : Layout.fits l)
    (left : Bound K l x t) (right : Bound K l y u)
    (bind : Agrees K (l.message x) (l.message y)) (same : x.binding = y.binding) :
    l.fields x = l.fields y := by
  rw [bindingDigest fits left, bindingDigest fits right] at same
  exact vectorInjective (List.append_cancel_left (bind same))

theorem via {x y : Packet} {l : Layout} (same : l.fields x = l.fields y)
    {off n source} (r : Routes l.atByte off n source) (fit : off + n ≤ l.count) :
    ∀ i : Fin n, x.value (source i.val) = y.value (source i.val) := by
  intro i
  have e := congrFun same ⟨off+i.val, by omega⟩
  simp only [Layout.fields,Packet.publicAt, r i] at e
  exact e

theorem sameNetwork {x y : Packet} {l : Layout} (same : l.fields x = l.fields y)
    (a : Routes l.atByte 0 8 Source.network)
    (b : Routes l.atByte 10 32 (fun i => .network (8+i))) (fit : 42 ≤ l.count) :
    x.network = y.network := by
  funext i
  apply Fin.ext
  have e : x.value (.network i.val) = y.value (.network i.val) := by
    by_cases low : i.val < 8
    · exact via same a (by omega) ⟨i.val,low⟩
    · have hi := via same b fit ⟨i.val-8,by omega⟩
      simpa only [Nat.add_sub_of_le (Nat.le_of_not_lt low)] using hi
  simpa only [Packet.value, dif_pos i.isLt] using e

theorem sameField {x y : Packet} {l : Layout} (same : l.fields x = l.fields y)
    {off n base} (r : Routes l.atByte off n (raw base)) (fit : off + n ≤ l.count) :
    x.field base n = y.field base n := by
  apply readEqual
  exact fun i hi => via same r fit ⟨i,hi⟩

theorem sameDigestField {x y : Packet} {l : Layout} (same : l.fields x = l.fields y)
    {off base} (r : Routes l.atByte off 32 (raw base)) (fit : off + 32 ≤ l.count) :
    x.digest base = y.digest base := by
  funext i
  exact Fin.ext (via same r fit i)

theorem sameContext {x y : Packet} {l : Layout} (same : l.fields x = l.fields y)
    {off base} (r : Routes l.atByte off 32 (contextAt base)) (fit : off + 32 ≤ l.count) :
    x.contextDigest base = y.contextDigest base := by
  funext i
  exact Fin.ext (via same r fit i)

-- Consequences of matching statement digests under binding on this
-- pair. There is no assumption that the packets themselves are equal.
theorem paymentBound {x y : Packet} {K t u}
    (left : Bound K coinLayout x t) (right : Bound K coinLayout y u)
    (bind : Agrees K (coinLayout.message x) (coinLayout.message y)) (eq : x.binding = y.binding) :
    x.network = y.network ∧ x.digest nodeRoot = y.digest nodeRoot ∧
    x.digest nodeMarker = y.digest nodeMarker ∧
    x.digest nodeRemainder = y.digest nodeRemainder ∧
    x.recipient = y.recipient ∧ x.out = y.out ∧ x.fee = y.fee ∧
    (∀ i : Fin 380, x.byte (nodeNote+i.val) = y.byte (nodeNote+i.val)) ∧
    (∀ i : Fin 16, x.byte (nodeRemainderTag+i.val) = y.byte (nodeRemainderTag+i.val)) := by
  have h := fieldsAgree bindingFormat.1 left right bind eq
  exact ⟨sameNetwork h coinChainRoute coinGenesisRoute (by decide),
    sameDigestField h coinRootRoute (by decide), sameDigestField h coinMarkerRoute (by decide),
    sameDigestField h coinRemainderRoute (by decide),
    sameField h coinRecipientRoute (by decide), sameField h coinOutRoute (by decide),
    sameField h coinFeeRoute (by decide), via h coinNoteRoute (by decide),
    via h coinTagRoute (by decide)⟩

theorem dataBound {x y : Packet} {K t u}
    (left : Bound K dataLayout x t) (right : Bound K dataLayout y u)
    (bind : Agrees K (dataLayout.message x) (dataLayout.message y)) (eq : x.binding = y.binding) :
    x.network = y.network ∧ x.digest nodeRoot = y.digest nodeRoot ∧
    x.digest nodeMarker = y.digest nodeMarker ∧ x.recipient = y.recipient ∧
    x.fee = y.fee ∧ x.content = y.content ∧
    x.publicAt dataRoute 46 = y.publicAt dataRoute 46 := by
  have h := fieldsAgree bindingFormat.2.1 left right bind eq
  exact ⟨sameNetwork h dataChainRoute dataGenesisRoute (by decide),
    sameDigestField h dataRootRoute (by decide), sameDigestField h dataMarkerRoute (by decide),
    sameField h dataRecipientRoute (by decide), sameField h dataFeeRoute (by decide),
    funext (via h dataCfRoute (by decide)), congrFun h ⟨46,by decide⟩⟩

theorem holdingBound {x y : Packet} {K t u}
    (left : Bound K holdLayout x t) (right : Bound K holdLayout y u)
    (bind : Agrees K (holdLayout.message x) (holdLayout.message y)) (eq : x.binding = y.binding) :
    x.network = y.network ∧ x.contextDigest 0 = y.contextDigest 0 ∧
    x.contextDigest 32 = y.contextDigest 32 ∧ x.contextDigest 64 = y.contextDigest 64 ∧
    x.contextDigest 96 = y.contextDigest 96 ∧ x.contextDigest 128 = y.contextDigest 128 := by
  have h := fieldsAgree bindingFormat.2.2.1 left right bind eq
  exact ⟨sameNetwork h holdChainRoute holdGenesisRoute (by decide),
    sameContext h holdRootRoute (by decide), sameContext h holdSetRoute (by decide),
    sameContext h holdVerifierRoute (by decide), sameContext h holdChallengeRoute (by decide),
    sameContext h holdCfRoute (by decide)⟩

theorem differentPurpose {x y : Packet} {K t u}
    (left : Bound K dataLayout x t) (right : Bound K dataLayout y u)
    (release : x.byte nodePurpose = nodeRelease) (revoke : y.byte nodePurpose = nodeRevoke)
    (bind : Agrees K (dataLayout.message x) (dataLayout.message y)) : x.binding ≠ y.binding := by
  intro same
  have p := (dataBound left right bind same).2.2.2.2.2.2
  rw [releasePurpose release,revokePurpose revoke] at p
  contradiction

theorem separateDomains {x y : Packet} {K t u} {l r : Layout}
    (forms : (l = coinLayout ∧ r = dataLayout) ∨
             (l = coinLayout ∧ r = holdLayout) ∨
             (l = dataLayout ∧ r = holdLayout))
    (left : Bound K l x t) (right : Bound K r y u)
    (bind : Agrees K (l.message x) (r.message y)) : x.binding ≠ y.binding := by
  have hs : l.fits ∧ r.fits ∧ l.tag.length + l.count ≠ r.tag.length + r.count := by
    rcases forms with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨bindingFormat.1,bindingFormat.2.1,by decide⟩
    · exact ⟨bindingFormat.1,bindingFormat.2.2.1,by decide⟩
    · exact ⟨bindingFormat.2.1,bindingFormat.2.2.1,by decide⟩
  intro same
  rw [bindingDigest hs.1 left,bindingDigest hs.2.1 right] at same
  have e := congrArg List.length (bind same)
  apply hs.2.2
  simpa only [Layout.message,List.length_append,List.length_ofFn] using e

end Ghost.Opening
#print axioms Ghost.Opening.bindingFormat
#print axioms Ghost.Opening.bindingDigest
#print axioms Ghost.Opening.fieldsAgree
#print axioms Ghost.Opening.paymentBound
#print axioms Ghost.Opening.dataBound
#print axioms Ghost.Opening.holdingBound
#print axioms Ghost.Opening.differentPurpose
#print axioms Ghost.Opening.separateDomains

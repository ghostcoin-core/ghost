import Accounting

/- Commitment bytes, independently selected by the node and proof system.
   All reasoning here is about encoding, selection and composition.
   The digest primitive remains a parameter. -/
namespace Ghost.Opening

def vector (w : Word) := List.ofFn (fun i : Fin 32 => w i.val)
def digestList (d : Digest) := vector (digestNat d)

def digit (v n i : Nat) := v / 256 ^ (n - 1 - i) % 256
def encoded (v : Nat) := vector (digit v 32)

theorem vectorEq {x y : Word} (h : ∀ i < 32, x i = y i) :
    vector x = vector y := by
  unfold vector
  exact congrArg List.ofFn (funext (fun i => h i.val i.isLt))

theorem digestEq {a b : Digest} (h : digestList a = digestList b) : a = b := by
  funext i
  have same := congrArg (fun xs : List Nat => xs[i.val]?) h
  have aux := i.isLt
  simp only [digestList, vector, List.getElem?_ofFn, dif_pos aux, digestNat, Option.some.injEq] at same
  exact Fin.ext same

theorem readDigit (w : Word) (n : Nat) (bound : ∀ i < n, w i < 256) :
    ∀ i < n, digit (readBE w n) n i = w i := by
  induction n with
  | zero => intro i hi; contradiction
  | succ n ih =>
    intro i hi
    have small := bound n (by omega)
    by_cases h : i = n
    · subst i
      simp only [digit, readBE, Nat.add_sub_cancel, Nat.sub_self, Nat.pow_zero, Nat.div_one]
      omega
    · have less : i < n := by omega
      have z := ih (fun j hj => bound j (by omega)) i less
      unfold digit at z ⊢
      rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, Nat.pow_succ',
          ← Nat.div_div_eq_div_mul, readBE, show (readBE w n * 256 + w n) / 256 = readBE w n by omega]
      exact z

theorem recode {w : Word} (h : Bytes32 w) : encoded (amount w) = vector w :=
  vectorEq (readDigit w 32 h)

theorem commitmentFormats :
    coin.commitmentTag = nodeCoinTag ∧ coin.typeTag = nodeCoinKind ∧
    data.commitmentTag = nodeDataTag ∧ data.typeTag = nodeDataKind ∧
    hold.commitmentTag = nodeDataTag ∧ hold.typeTag = nodeDataKind ∧
    data.fingerprintTag = hold.fingerprintTag ∧ data.markerTag = hold.markerTag ∧
    coin.treeTag = nodeCoinTree ∧ data.treeTag = nodeDataTree ∧ hold.treeTag = nodeDataTree ∧
    treeDepth = nodeDepth ∧ treeDepth = 32 ∧
    commitVersion = 3 ∧ reserveWord = encoded nodeReserve ∧
    changeFingerprint = 936 ∧ changeCommitment = 984 ∧ changeOutput = 111 ∧
    coin.commitmentRow = 120 ∧ data.commitmentRow = 48 ∧ hold.commitmentRow = 48 ∧
    coin.treeRow = 144 ∧ data.treeRow = 72 ∧ hold.treeRow = 72 ∧
    coin.fingerprintStart = 26 ∧ data.fingerprintStart = 26 ∧ hold.fingerprintStart = 26 ∧
    coin.markerRow = coin.treeRow + treeDepth * rounds ∧
    data.markerRow = data.treeRow + treeDepth * rounds ∧
    hold.markerRow = hold.treeRow + treeDepth * rounds :=
  by decide +kernel

def nodeLeaf (K : Hash) (kind : Kind) (f : Digest) (v : Nat) : Digest :=
  match kind with
  | .coinV2 => K (nodeCoinTag ++ nodeCoinKind ++ digestList f ++ encoded v)
  | .dataV2 => K (nodeDataTag ++ nodeDataKind ++ encoded nodeReserve ++ digestList f)

def Input.commitment (K : Hash) (a : Input) :=
  nodeLeaf K a.kind (K ((plan a.kind).fingerprintTag ++ List.ofFn a.body)) a.value

def Use.successor (u : Use) : Input :=
  ⟨u.packet.network, .coinV2,
    (fun i => readBlock u.witness changeFingerprint (coin.fingerprintStart + i.val)),
    amount (hidden u.witness changeCommitment)⟩

def digestAt (t : Trace) (last : Nat) (j : Fin 16) :=
  t last (digestCols[j.val]?.getD 0) % modulus

def Reports (t : Trace) (last : Nat) (d : Digest) : Prop :=
  ∀ j, digestAt t last j = pairLE (digestNat d) j

-- The selected input and change hashes each use two fingerprint blocks.
-- The link is the 16 limb checks at the transition into the next block.
def bodyAt (t : Trace) (row : Nat) (p : Plan) : Bytes 178 :=
  fun i => readBlock t row (p.fingerprintStart + i.val)

def linkAt (t : Trace) (row start : Nat) : Word :=
  fun i => readBlock t row (start + i)

def fpHash (K : Hash) (t : Trace) (row : Nat) (p : Plan) :=
  K (p.fingerprintTag ++ List.ofFn (bodyAt t row p))

def commitMessage (p : Plan) (isCoin : Bool) (prev v : List Nat) :=
  if isCoin then p.commitmentTag ++ p.typeTag ++ prev ++ v
  else p.commitmentTag ++ p.typeTag ++ reserveWord ++ prev

def priorOffset (isCoin : Bool) := if isCoin then 27 else 59

structure LeafRows (K : Hash) (p : Plan) (t : Trace) (row next : Nat) (isCoin : Bool) : Prop where
  adjacent : next = row + 2 * rounds
  fingerprint : Reports t (next - 1) (fpHash K t row p)
  bytes : Bytes32 (linkAt t next (priorOffset isCoin))
  prev : ∀ j, pairLE (linkAt t next (priorOffset isCoin)) j % modulus = digestAt t (next - 1) j
  evaluated : Reports t (next + rounds - 1) (K (commitMessage p isCoin
    (vector (linkAt t next (priorOffset isCoin))) (vector (linkAt t next 59))))

theorem leafLink {K p t row next isCoin} (h : LeafRows K p t row next isCoin) :
    Reports t (next + rounds - 1) (K (commitMessage p isCoin
      (digestList (fpHash K t row p)) (vector (linkAt t next 59)))) := by
  have e := vectorEq (unpack h.bytes (digestBound _) (fun j =>
    (h.prev j).trans (h.fingerprint j)))
  have out := h.evaluated
  rw [e] at out
  exact out

theorem hiddenMessage {t : Trace} {row : Nat} (h : Bytes32 (hidden t row)) :
    vector (linkAt t row 59) = encoded (amount (hidden t row)) := by
  rw [recode h]
  apply vectorEq
  intro i hi
  have small := h i hi
  have idx : 59 + i < blockBytes := by unfold blockBytes; omega
  unfold linkAt readBlock firstRow
  rw [Nat.div_eq_of_lt idx, Nat.mod_eq_of_lt idx, Nat.zero_mul, Nat.add_zero]
  have base : blockBase + 8 * (59 + i) = 3105 + 8 * i := by unfold blockBase; omega
  rw [base]
  exact Nat.mod_eq_of_lt (show hidden t row i < modulus by unfold modulus; omega)

theorem coinLeaf {K t row next} (h : LeafRows K coin t row next true)
    (ok : Bytes32 (hidden t next)) :
    Reports t (next + rounds - 1) (nodeLeaf K .coinV2 (fpHash K t row coin)
      (amount (hidden t next))) := by
  have eq := leafLink h
  rw [hiddenMessage ok] at eq
  exact eq

theorem dataLeaf {K t p} (kind : p = data ∨ p = hold)
    (h : LeafRows K p t p.fingerprintRow p.commitmentRow false) :
    Reports t (p.commitmentRow + rounds - 1)
      (nodeLeaf K .dataV2 (fpHash K t p.fingerprintRow p) reserve) := by
  have eq := leafLink h
  have reserveEq : reserveWord = encoded nodeReserve := by decide +kernel
  simp only [commitMessage, Bool.false_eq_true, if_false, reserveEq] at eq
  rcases kind with rfl | rfl <;> exact eq

-- The final digest of the change goes into the bytes that the node appends.
def Published (t : Trace) (last : Nat) (pv : Word) (dst : Nat) : Prop :=
  ∀ j, pairLE (published pv dst) j % modulus = digestAt t last j

theorem readOutput {x : Packet} {route dst base t last d}
    (r : Routes route dst 32 (raw base))
    (published' : Published t last (x.publicAt route) dst) (rep : Reports t last d) :
    x.digest base = d := by
  have bounded : Bytes32 (published (x.publicAt route) dst) := by
    intro i hi
    have h := readSlice x r ⟨i,hi⟩
    exact lt_of_eq_of_lt h (x.envelope (base + i)).isLt
  have eq := unpack bounded (digestBound d) (fun j => (published' j).trans (rep j))
  funext i
  apply Fin.ext
  have h := (readSlice x r i).symm.trans (eq i.val i.isLt)
  simpa only [Packet.digest, Packet.byte, digestNat, dif_pos i.isLt] using h

structure OutputRows (K : Hash) (u : Use) : Prop where
  proof : CoinVerified K u.packet u.witness
  action : u.action = .coin
  change : LeafRows K coin u.witness changeFingerprint changeCommitment true
  published : Published u.witness (changeCommitment + rounds - 1)
    (u.packet.publicAt coinRoute) changeOutput

theorem actualChange {K u} (h : OutputRows K u) :
    u.packet.digest nodeRemainder = u.successor.commitment K ∧
    u.change = u.successor.value := by
  constructor
  · have out := coinLeaf h.change (amountBytes h.proof.2.2).2
    exact readOutput coinRemainderRoute h.published out
  · simp [Use.change, Use.kind, h.action, Use.successor]

def InputRows (K : Hash) (u : Use) : Prop :=
  match u.kind with
  | .coinV2 => LeafRows K coin u.witness coin.fingerprintRow coin.commitmentRow true
  | .dataV2 => LeafRows K data u.witness data.fingerprintRow data.commitmentRow false

theorem actualInput {K u} (h : Verified K u) (rows : InputRows K u) :
    Reports u.witness ((plan u.kind).treeRow - 1) (u.input.commitment K) := by
  obtain ⟨act,x,t⟩ := u
  cases act with
  | coin =>
    have p : CoinVerified K x t := h
    have coinRows : LeafRows K coin t coin.fingerprintRow coin.commitmentRow true := rows
    exact coinLeaf coinRows (amountBytes p.2.2).1
  | release | revoke =>
    exact dataLeaf (.inl rfl) (show LeafRows K data t data.fingerprintRow data.commitmentRow false from rows)

end Ghost.Opening
#print axioms Ghost.Opening.digestEq
#print axioms Ghost.Opening.recode
#print axioms Ghost.Opening.commitmentFormats
#print axioms Ghost.Opening.leafLink
#print axioms Ghost.Opening.hiddenMessage
#print axioms Ghost.Opening.coinLeaf
#print axioms Ghost.Opening.dataLeaf
#print axioms Ghost.Opening.readOutput
#print axioms Ghost.Opening.actualChange
#print axioms Ghost.Opening.actualInput

import BodyDeposit

namespace Ghost.CommitBody
open Opening

-- The client copies a u128 into the low half of a zeroed word. This
-- equality is bytewise and only needs the source type's numerical bound.
theorem wordLayout {v : Nat} (h : v < 2^128) : rustWord v = fixed 32 v := by
  unfold rustWord
  apply List.ext_getElem
  · simp [fixed]
  · intro i _ _
    by_cases low : i < 16
    · rw [List.getElem_append_left (by simpa using low), List.getElem_replicate]
      have bound : v < 256^(32-1-i) := Nat.lt_of_lt_of_le
        (show v < 256^16 from h) (Nat.pow_le_pow_right (by decide) (by omega))
      simp only [fixed,List.getElem_ofFn,digit,Nat.div_eq_of_lt bound]
    · rw [List.getElem_append_right (by simp; omega)]
      have shift : 16-1-(i-16) = 32-1-i := by omega
      simp only [fixed,List.getElem_ofFn,List.length_replicate,digit,shift]

theorem wordUnique {x y} (hx : x < 2^128) (hy : y < 2^128)
    (eq : rustWord x = rustWord y) : x = y := by
  rw [wordLayout hx, wordLayout hy] at eq
  exact sameAmount (Nat.lt_trans hx (by decide)) (Nat.lt_trans hy (by decide)) eq

theorem fpBytes (fp : Digest) : rawBytes fp = digestList fp := by
  unfold rawBytes digestList vector
  apply congrArg List.ofFn
  funext i
  simp [digestNat]

theorem goOperand (K : Hash) (d : Deposit) :
    goLeaf K d.kind (goFields d.payload) d.value = d.leaf K := by
  rw [decodeDeposit]
  unfold goLeaf fields Deposit.leaf nodeLeaf
  cases d.kind <;> simp only [fpBytes] <;> rfl

theorem rustOperand (K : Hash) (d : Deposit) (ok : d.ok) :
    rustLeaf K d.kind (fields d) d.value = d.leaf K := by
  have lt := (amountBound ((okIff d).mp ok).2.2).2
  rw [← goOperand, decodeDeposit]
  unfold rustLeaf goLeaf
  cases d.kind with
  | coinV2 => rw [wordLayout (Nat.lt_trans lt (by decide))]
  | dataV2 => rw [wordLayout (show rustReserve < 2^128 by decide)]; rfl

-- Operand tuple in order: balance check, total-in addition, debit, tag
-- passed to AppendTagged. Actual mutation depends on the state backend.
theorem effects (d : Deposit) (ok : d.ok) :
    goEffects d.kind (goFields d.payload) d.value =
      (d.value, d.value, d.value, rawBytes d.lookup) := by
  rw [decodeDeposit]
  have h := ((okIff d).mp ok).2.2
  cases e : d.kind with
  | coinV2 => rfl
  | dataV2 =>
    rw [e] at h
    change d.value = nodeReserve at h
    rw [h]
    rfl

theorem receiptBytes (K : Hash) (d : Deposit) (loc : Location) :
    goReceipt d.kind loc (goLeaf K d.kind (goFields d.payload) d.value)
      (goFields d.payload) d.value = d.logData K loc := by
  rw [goOperand, decodeDeposit]
  unfold goReceipt Deposit.logData Deposit.logAmount
  cases d.kind <;> simp only [List.append_nil] <;> rfl

theorem receiptAmount (K : Hash) (d : Deposit) (loc : Location) (ok : d.ok)
    (coin : d.kind = .coinV2) :
    piece (d.logData K loc) 40 72 = rustWord d.value := by
  have lt := (amountBound ((okIff d).mp ok).2.2).2
  rw [wordLayout (Nat.lt_trans lt (by decide))]
  unfold Deposit.logData Deposit.logAmount
  rw [coin, List.append_assoc _ (rawBytes d.note)]
  exact sliceEq (by simp [fixed,rawBytes]) (by simp [fixed])

theorem recordPieces {loc leaf amount note salt : Wire} {n : Nat}
    (l : loc.length = 8) (f : leaf.length = 32) (a : amount.length = n)
    (b : note.length = 380) (s : salt.length = 16) :
    let w := loc ++ leaf ++ amount ++ note ++ salt
    piece w 8 40 = leaf ∧ piece w (40+n) (420+n) = note ∧
      piece w (w.length-16) w.length = salt := by
  dsimp only
  have left := sliceEq (a := loc) (b := leaf) (c := amount ++ note ++ salt)
    (hi := 40) l f
  have mid := sliceEq (a := loc ++ leaf ++ amount) (b := note) (c := salt)
    (lo := 40+n) (hi := 420+n) (by simp only [List.length_append,l,f,a]) (by rw [b]; omega)
  have right := sliceEq (a := loc ++ leaf ++ amount ++ note) (b := salt) (c := [])
    (lo := (loc ++ leaf ++ amount ++ note ++ salt).length-16)
    (hi := (loc ++ leaf ++ amount ++ note ++ salt).length)
    (by simp only [List.length_append,s,Nat.add_sub_cancel]) (by rw [s,List.length_append,s]; omega)
  simp only [List.append_assoc,List.append_nil] at left mid right ⊢
  exact ⟨left,mid,right⟩

-- The current single-topic branch has already selected the deposit
-- emitter, topic and length. Old receipt versions take different branches.
theorem recorded (K : Hash) (d : Deposit) (loc : Location) :
    goRecorded d.kind (d.logData K loc) = (rawBytes (d.leaf K), rawBytes d.note, rawBytes d.salt) := by
  have pieces := recordPieces (loc := fixed 4 loc.tree ++ fixed 4 loc.position)
    (leaf := rawBytes (d.leaf K)) (amount := d.logAmount)
    (note := rawBytes d.note) (salt := rawBytes d.salt) (n := d.logAmount.length)
    (by simp [fixed]) (by simp only [rawBytes,List.length_ofFn]) rfl (by simp only [rawBytes,List.length_ofFn,sizeNote])
    (by simp only [rawBytes,List.length_ofFn,saltWidth])
  change piece (d.logData K loc) 8 40 = _ ∧
    piece (d.logData K loc) (40+d.logAmount.length) (420+d.logAmount.length) = _ ∧
    piece (d.logData K loc) ((d.logData K loc).length-16) (d.logData K loc).length = _ at pieces
  obtain ⟨f,n,s⟩ := pieces
  unfold goRecorded
  rw [f,s]
  unfold Deposit.logAmount at n
  cases e : d.kind <;> rw [e] at n <;> simp only [fixed, List.length_ofFn, List.length_nil] at n <;>
    exact congrArg (fun x => (rawBytes (d.leaf K),x,rawBytes d.salt)) n

theorem applied (K : Hash) {w k a} (h : Octets w) (accepted : goParse k w a = .ok) (loc : Location) :
    ∃ d, Represents k w a d ∧
      rustLeaf K k (fields d) d.value = goLeaf K k (goFields w) d.value ∧
      goEffects k (goFields w) d.value = (d.value, d.value, d.value, rawBytes d.lookup) ∧
      goReceipt k loc (d.leaf K) (goFields w) d.value = d.logData K loc ∧
      (d.logData K loc).length = (if k = .coinV2 then 468 else 436) ∧
      goRecorded k (d.logData K loc) = (rawBytes (d.leaf K), rawBytes d.note, rawBytes d.salt) := by
  obtain ⟨d,r⟩ := (acceptedIff h k a).mp accepted
  refine ⟨d,r,?_⟩
  rw [← r.1, ← r.2.1, rustOperand K d r.2.2.2, goOperand]
  have log := receiptBytes K d loc
  rw [goOperand] at log
  exact ⟨rfl,effects d r.2.2.2,log,receiptSizeOfDeposit d K loc,recorded K d loc⟩

#print axioms wordLayout
#print axioms wordUnique
#print axioms fpBytes
#print axioms goOperand
#print axioms rustOperand
#print axioms effects
#print axioms receiptBytes
#print axioms receiptAmount
#print axioms recordPieces
#print axioms recorded
#print axioms applied

end Ghost.CommitBody

import Notices

/- Ordinary receipt framing. Work with the original bytes, including the
   note, even though the observation needed by the single-use proof is
   smaller. Positions and payout amounts use big-endian order. -/
namespace Ghost.Opening

def fixed (n v : Nat) := List.ofFn (fun i : Fin n => digit v n i.val)

def fieldBytes (x : Packet) (off n : Nat) :=
  List.ofFn (fun i : Fin n => x.byte (off + i.val))

theorem fieldBound (x : Packet) (off n : Nat) : x.field off n < 256^n := by
  unfold Packet.field
  induction n with
  | zero => simp only [readBE,Nat.pow_zero,Nat.lt_succ_self]
  | succ n ih =>
    have lt := (x.envelope (off+n)).isLt
    rw [readBE,Nat.pow_succ]
    change _ * 256 + (x.envelope (off+n)).val < _
    omega

theorem fixedSame {v z n} (left : v < 256^n) (right : z < 256^n)
    (same : fixed n v = fixed n z) : v = z := by
  have digits := vectorInjective same
  rw [← wordRoundTrip v n left,← wordRoundTrip z n right]
  apply readEqual
  intro i h
  exact congrFun digits ⟨i,h⟩

theorem encodedField (x : Packet) (off n : Nat) :
    fixed n (x.field off n) = fieldBytes x off n := by
  apply congrArg List.ofFn
  funext i
  exact readDigit (published x.byte off) n (fun j _ => (x.envelope (off+j)).isLt) i.val i.isLt

def paymentData (x : Packet) (atPos : Location) :=
  fixed 4 atPos.tree ++ fixed 4 atPos.position ++ fieldBytes x nodeRemainder 32 ++
  fieldBytes x nodeNote sizeNote ++ fieldBytes x nodeRecipient 20 ++ fixed 32 x.out

def decisionData (x : Packet) :=
  [x.byte nodePurpose] ++ fieldBytes x nodeRecipient 20

theorem payloadLengths (x : Packet) (loc : Location) :
    (paymentData x loc).length = 472 ∧ (decisionData x).length = 21 := by
  simp only [paymentData,decisionData,fieldBytes,fixed,List.length_append,List.length_ofFn,List.length_cons,List.length_nil]
  decide

theorem decisionBytes {x y : Packet}
    (same : decisionData x = decisionData y) :
    x.byte nodePurpose = y.byte nodePurpose ∧ x.recipient = y.recipient := by
  have h : x.byte nodePurpose = y.byte nodePurpose ∧
      fieldBytes x nodeRecipient 20 = fieldBytes y nodeRecipient 20 := by
    simpa only [decisionData,List.cons_append,List.nil_append,List.cons.injEq] using same
  refine ⟨h.1,fixedSame (fieldBound _ _ _) (fieldBound _ _ _) ?_⟩
  unfold Packet.recipient
  rw [encodedField,encodedField,h.2]

theorem paymentBytes {x y : Packet} {p q : Location} (a : p.valid) (b : q.valid)
    (same : paymentData x p = paymentData y q) :
    p = q ∧ x.digest nodeRemainder = y.digest nodeRemainder ∧
    fieldBytes x nodeNote sizeNote = fieldBytes y nodeNote sizeNote ∧
    x.recipient = y.recipient ∧ x.out = y.out := by
  unfold paymentData at same
  have amounts := List.append_inj same
    (by simp only [List.length_append,fieldBytes,fixed,List.length_ofFn])
  have parties := List.append_inj amounts.1
    (by simp only [List.length_append,fieldBytes,fixed,List.length_ofFn])
  have notes := List.append_inj parties.1
    (by simp only [List.length_append,fieldBytes,fixed,List.length_ofFn])
  have leaves := List.append_inj notes.1
    (by simp only [List.length_append,fixed,List.length_ofFn])
  have whereAt := List.append_inj leaves.1 (by simp only [fixed,List.length_ofFn])
  have both := (locationFormat a).2.2.2
  have that := (locationFormat b).2.2.2
  have tree := fixedSame (n := 4) (by exact both.1) (by exact that.1) whereAt.1
  have pos := fixedSame (n := 4) (by exact both.2) (by exact that.2) whereAt.2
  refine ⟨?_,?_,notes.2,?_,fixedSame (fieldBound _ _ _) (fieldBound _ _ _) amounts.2⟩
  · cases p; cases q; simp only [Location.mk.injEq]; exact ⟨tree,pos⟩
  · funext i
    exact Fin.ext (congrFun (vectorInjective leaves.2) i)
  · apply fixedSame (fieldBound _ _ 20) (fieldBound _ _ 20)
    rw [encodedField,encodedField,parties.2]

-- Projection for an encoded log after extracting and checking its emitting
-- address and first topic. The inclusion assumption fixes this log.
structure LogBody where
  emitter : Spend.Address
  marker : Spend.Word
  payload : List Nat

def logBody (u : Use) (p : Location) : LogBody :=
  match u.kind with
  | .coinV2 => ⟨Journal.coinTree,u.packet.marker,paymentData u.packet p⟩
  | .dataV2 => ⟨Journal.dataTree,u.packet.marker,decisionData u.packet⟩

def sizedLog (u : Use) (p : Location) := u.kind = .coinV2 → p.valid

theorem logDeterminesNotice {u v : Use} {p q}
    (a : sizedLog u p) (b : sizedLog v q) (same : logBody u p = logBody v q) :
    Request.notice p (.spend u) = Request.notice q (.spend v) := by
  have apart : Journal.coinTree ≠ Journal.dataTree := by decide +kernel
  have account := congrArg LogBody.emitter same
  have tag := congrArg LogBody.marker same
  have bytes := congrArg LogBody.payload same
  cases hu : u.kind <;> cases hv : v.kind <;>
    simp only [logBody,hu,hv] at account tag bytes <;>
    simp only [Request.notice,hu,hv]
  · obtain ⟨rfl,leaf,_,party,out⟩ := paymentBytes (a hu) (b hv) bytes
    rw [party,out]
    unfold record
    rw [tag,leaf]
  · exact False.elim (apart account)
  · exact False.elim (apart account.symm)
  · obtain ⟨purpose,party⟩ := decisionBytes bytes
    rw [tag,purpose,party]

-- Receipt logs need their own party and purpose. The topic
-- containing the marker alone cannot supply either field.
theorem differentLog {K u v p q}
    (x : Verified K u) (y : Verified K v)
    (release : u.action = .release) (revoke : v.action = .revoke) :
    logBody u p ≠ logBody v q := by
  have h : u.kind = .dataV2 := by simp [Use.kind,release]
  have k : v.kind = .dataV2 := by simp [Use.kind,revoke]
  have hx := purposeMeans x h
  have hy := purposeMeans y k
  intro same
  have eq := congrArg LogBody.payload same
  simp only [logBody,h,k] at eq
  have samePurpose := (decisionBytes eq).1
  simp [release] at hx
  simp [revoke] at hy
  exact (by decide : nodeRelease ≠ nodeRevoke) (hx.symm.trans (samePurpose.trans hy))

end Ghost.Opening
#print axioms Ghost.Opening.fieldBound
#print axioms Ghost.Opening.fixedSame
#print axioms Ghost.Opening.encodedField
#print axioms Ghost.Opening.payloadLengths
#print axioms Ghost.Opening.paymentBytes
#print axioms Ghost.Opening.decisionBytes
#print axioms Ghost.Opening.logDeterminesNotice
#print axioms Ghost.Opening.differentLog

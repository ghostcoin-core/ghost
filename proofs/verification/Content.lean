import Holding

/- What a verifier learns about the data. The statement binds a
   fingerprint. Authenticating any supplied file against the fingerprint
   and selecting the chain are separate tasks. -/
namespace Ghost.Opening

def Input.content (a : Input) : Bytes 32 := fun i => a.body ⟨114 + i.val, by omega⟩
def Input.rule (a : Input) : Bytes 32 := fun i => a.body ⟨146 + i.val, by omega⟩

-- Each public row selector identifies a source byte in the second
-- permutation of the commitment fingerprint. The holding rule is private.
def BindsBytes (p : Plan) (t : Trace) (pv : Word) (start off : Nat) :=
  ∀ i : Fin 32,
    readBlock t p.fingerprintRow (p.fingerprintStart + (start + i.val)) =
      pv (off+i.val) % modulus

def DataFields (x : Packet) (t : Trace) : Prop :=
  BindsBytes data t (x.publicAt dataRoute) 114 dataContent ∧
  BindsBytes data t (x.publicAt dataRoute) 146 dataRule

def HoldFields (x : Packet) (t : Trace) : Prop :=
  BindsBytes hold t (x.publicAt holdRoute) 114 holdContent

def Packet.content (x : Packet) : Bytes 32 :=
  fun i => x.byte (nodeCf+i.val)

def Packet.requested (x : Packet) : Bytes 32 :=
  fun i => (x.context (128+i.val)).val

theorem contentFormat :
    dataContent = 207 ∧ dataRule = 175 ∧ holdContent = 175 ∧
    data.fingerprintStart + 114 = blockBytes + 4 ∧
    hold.fingerprintStart + 114 = blockBytes + 4 ∧
    data.fingerprintStart + 146 + 32 < 2*blockBytes ∧
    data.typeTag = [2,2] ∧ hold.typeTag = data.typeTag := by decide +kernel

theorem dataContentMatches {u : Use} (k : u.kind = .dataV2)
    (h : DataFields u.packet u.witness) :
    u.input.content = u.packet.content ∧ u.input.rule = (fun _ => 0) := by
  constructor
  · funext i
    simp only [Use.input, k, plan, Input.content, fingerprint, Packet.content]
    have source := readSlice u.packet dataCfRoute i
    have small := (u.packet.envelope (nodeCf+i.val)).isLt
    rw [h.1 i, show dataContent = 207 by rfl, source]
    exact Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))
  · funext i
    simp only [Use.input, k, plan, Input.rule, fingerprint]
    rw [h.2 i, show dataRule = 175 by rfl, Packet.publicAt, dataRuleRoute i]
    rfl

theorem holdContentMatches {x t} (h : HoldFields x t) :
    (heldInput x t).content = x.requested := by
  funext i
  simp only [heldInput, Input.content, fingerprint, Packet.requested]
  rw [h i, show holdContent = 175 by rfl, Packet.publicAt, holdCfRoute i]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (x.context (128+i.val)).isLt (by decide))

theorem sameContent {u : Use} {x t} (h : u.input = heldInput x t)
    (a : DataFields u.packet u.witness) (b : HoldFields x t) :
    u.packet.content = x.requested ∧ (heldInput x t).rule = (fun _ => 0) := by
  have kind : u.kind = .dataV2 := congrArg Input.kind h
  have fields := dataContentMatches kind a
  rw [h,holdContentMatches b] at fields
  exact ⟨fields.1.symm,fields.2⟩

-- The marker index alone records no purpose or party. A recipient
-- needs the actual log from the retained data transaction.
def HasLog (a : Input) (s : Spend.Store) (es : List Entry)
    (purpose party : Nat) (marker : Spend.Word) : Prop :=
  ∃ u ∈ (replay s es).2, u.kind = .dataV2 ∧ u.input = a ∧
    DataLog u.packet = (purpose, party, marker)

theorem purposeMeans {u : Use} {K : Hash} (ok : Verified K u) (dataKind : u.kind = .dataV2) :
    (u.packet.byte nodePurpose = nodeRelease ∧ u.action = .release) ∨
    (u.packet.byte nodePurpose = nodeRevoke ∧ u.action = .revoke) := by
  obtain ⟨act,x,t⟩ := u
  cases act with
  | coin => contradiction
  | release => exact .inl ⟨ok.2.1, rfl⟩
  | revoke => exact .inr ⟨ok.2.1, rfl⟩

theorem decision {a s es p party marker K} (ok : Sound K es)
    (fields : ∀ u ∈ (replay s es).2, u.kind = .dataV2 → DataFields u.packet u.witness)
    (h : HasLog a s es p party marker) :
    ∃ u ∈ (replay s es).2, u.input = a ∧
      ((p = nodeRelease ∧ u.action = .release) ∨ (p = nodeRevoke ∧ u.action = .revoke)) ∧
      readBE (published (u.packet.publicAt dataRoute) 123) 20 = party ∧
      u.packet.content = a.content ∧ u.packet.out = 0 ∧ (a.slot K).2 = marker := by
  obtain ⟨u,win,kind,rfl,logEq⟩ := h
  have proof := verifiedWin ok win
  have what := purposeMeans proof kind
  have matchContent := (dataContentMatches kind (fields u win kind)).1.symm
  have same := congrArg Prod.snd (charged proof)
  have zero : u.packet.out = 0 := by
    obtain ⟨act,x,t⟩ := u
    cases act with
    | coin => contradiction
    | release | revoke => exact proof.2.2.1
  obtain ⟨rfl,rfl,rfl⟩ := (show u.packet.byte nodePurpose = p ∧
    u.packet.recipient = party ∧ u.packet.marker = marker from by simpa [DataLog] using logEq)
  exact ⟨u,win,rfl,what,(amountFields u.packet).2.2.2.2,matchContent,zero,same.symm⟩

theorem logUnique {a : Input} {s es p q x y m n K} (ok : Sound K es)
    (stable : Stable (a.slot K) s es)
    (left : HasLog a s es p x m) (right : HasLog a s es q y n) :
    p = q ∧ x = y ∧ m = n := by
  obtain ⟨u,hu,_,rfl,eu⟩ := left
  obtain ⟨v,hv,_,eq,ev⟩ := right
  rw [uniqueWin ok stable hu hv eq.symm] at eu
  simpa only [Prod.mk.injEq] using eu.symm.trans ev

theorem revokeRulesOutRelease {a : Input} {s es x m K} (ok : Sound K es)
    (stable : Stable (a.slot K) s es)
    (revoked : HasLog a s es nodeRevoke x m) :
    ¬ ∃ y n, HasLog a s es nodeRelease y n := by
  rintro ⟨y,n,h⟩
  have impossible := (logUnique ok stable revoked h).1
  contradiction

end Ghost.Opening
#print axioms Ghost.Opening.contentFormat
#print axioms Ghost.Opening.dataContentMatches
#print axioms Ghost.Opening.holdContentMatches
#print axioms Ghost.Opening.sameContent
#print axioms Ghost.Opening.purposeMeans
#print axioms Ghost.Opening.decision
#print axioms Ghost.Opening.logUnique
#print axioms Ghost.Opening.revokeRulesOutRelease

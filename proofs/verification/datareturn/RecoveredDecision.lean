import RefreshHistory

namespace Ghost.Recovery
open Opening

def contentOf (r : Record) : Opening.Bytes 32 := fun i => (r.fingerprint i).val

/-- Association supplied by the authenticated commitment and its
    receipt history. A marker set without receipts cannot supply this. -/
structure Evidence (K : Opening.Hash) (a : Input) (s : Spend.Store)
    (es : List Entry) (r : Record) (m : Nat) (xs : Spends) : Prop where
  sound : Sound K es
  stable : Stable (a.slot K) s es
  dataRows : ∀ u ∈ (replay s es).2, u.kind = .dataV2 → DataFields u.packet u.witness
  records : ∀ p, (m,p) ∈ xs → ∃ party, HasLog a s es p party (a.slot K).2
  identity : a.content = contentOf r
  marker : m = (a.slot K).2.toNat

variable {K : Opening.Hash} {a : Input} {s : Spend.Store} {es : List Entry}
    {r : Record} {m : Nat} {xs : Spends} {v w : Tip} {st : Status} {p q : Nat}

theorem provesPurpose (h : Evidence K a s es r m xs) (whereAt : located xs m st)
    (result : readAt w (report v st (some (xs.map Prod.snd))) = some (st,some p)) :
    w = v ∧ ∃ u ∈ (replay s es).2, u.input = a ∧
      ((p = nodeRelease ∧ u.action = .release) ∨ (p = nodeRevoke ∧ u.action = .revoke)) ∧
      u.packet.content = contentOf r ∧ u.packet.out = 0 ∧ u.packet.marker.toNat = m := by
  obtain ⟨tip,mem,_⟩ := fromReceipt whereAt _ (Or.inr rfl) result
  obtain ⟨party,log⟩ := h.records p mem
  obtain ⟨u,retained,input,action,_,fields,zero,_⟩ := decision h.sound h.dataRows log
  have eq := charged (verifiedWin h.sound retained)
  rw [input] at eq
  have marker : u.packet.marker = (a.slot K).2 := congrArg Prod.snd eq
  exact ⟨tip,u,retained,input,action,fields.trans h.identity,zero,by rw [marker,h.marker]⟩

theorem onePurpose (h : Evidence K a s es r m xs) (one : (m,p) ∈ xs) (two : (m,q) ∈ xs) :
    p = q := by
  obtain ⟨_,left⟩ := h.records p one
  obtain ⟨_,right⟩ := h.records q two
  exact (logUnique h.sound h.stable left right).1

theorem noRelease (h : Evidence K a s es r m xs) (whereAt : located xs m st)
    (result : readAt w (report v st (some (xs.map Prod.snd))) = some (st,some nodeRevoke)) :
    ¬ ∃ party marker, HasLog a s es nodeRelease party marker := by
  obtain ⟨_,mem,_⟩ := fromReceipt whereAt _ (Or.inr rfl) result
  obtain ⟨_,log⟩ := h.records _ mem
  exact revokeRulesOutRelease h.sound h.stable log

theorem fileAndDecision {cap f backup c}
    (h : Evidence K a s es r m xs) (whereAt : located xs m st)
    (result : readAt w (report v st (some (xs.map Prod.snd))) = some (st,some p))
    (paid : funded K cap r f backup) (ok : opens K cap r c)
    (binding : Agrees K (fileInput f) (fileInput c.plain)) :
    c.plain = f ∧ w = v ∧ ∃ u ∈ (replay s es).2,
       u.input = a ∧ u.packet.content = (fun i => (K (fileInput f) i).val) ∧
       (p = nodeRelease ∨ p = nodeRevoke) := by
  obtain ⟨tip,u,win,eq,kind,cf,_⟩ := provesPurpose h whereAt result
  refine ⟨recover paid ok binding,tip,u,win,eq,?_,kind.imp And.left And.left⟩
  rw [cf]
  funext i
  exact congrArg (fun d : Digest => (d i).val) paid.1.2

end Ghost.Recovery

#print axioms Ghost.Recovery.provesPurpose
#print axioms Ghost.Recovery.onePurpose
#print axioms Ghost.Recovery.noRelease
#print axioms Ghost.Recovery.fileAndDecision

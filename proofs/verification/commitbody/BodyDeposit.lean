import BodyAdmission

namespace Ghost.CommitBody
open Opening

theorem typedBytes {n} (x : Fin n → Fin 256) : Octets (rawBytes x) := by
  intro b h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact (x i).isLt

theorem octetAppend {a b} (l : Octets a) (r : Octets b) : Octets (a ++ b) := by
  intro x h
  exact (List.mem_append.mp h).elim (l x) (r x)

theorem octetSlice {w} (h : Octets w) (lo hi : Nat) : Octets (piece w lo hi) :=
  fun x m => h x (List.mem_of_mem_drop (List.mem_of_mem_take m))

theorem payloadOctets (d : Deposit) : Octets d.payload := by
  rw [← preparedBytes, layout]
  exact octetAppend (octetAppend (octetAppend (octetAppend
    (by simp [Octets]) (typedBytes d.fp)) (typedBytes d.salt)) (typedBytes d.note))
    (typedBytes d.lookup)

theorem asArray {n : Nat} {w : Wire} (len : w.length = n) (bytes : Octets w) :
    ∃ arr : Fin n → Fin 256, rawBytes arr = w := by
  subst n
  refine ⟨fun i => ⟨w[i.val], bytes _ (List.getElem_mem _)⟩, ?_⟩
  apply List.ext_getElem
  · simp [rawBytes]
  · intro i h j
    simp [rawBytes]

theorem nonzeroIff {n} (a : Fin n → Fin 256) :
    nonzero (rawBytes a) = true ↔ ∃ i, a i ≠ 0 := by
  unfold nonzero rawBytes
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b,h,z⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨i, fun e => (bne_iff_ne.mp z) (congrArg Fin.val e)⟩
  · rintro ⟨i,h⟩
    exact ⟨(a i).val, List.mem_ofFn.mpr ⟨i,rfl⟩, bne_iff_ne.mpr (fun e => h (Fin.ext e))⟩

theorem okIff (d : Deposit) :
    d.ok ↔ nonzero (fields d).fp = true ∧ nonzero (fields d).tag = true ∧
      Allowed d.kind d.value := by
  simp only [fields, nonzeroIff]
  rfl

theorem preparedIff (d : Deposit) :
    rustPrepare d.kind (fields d) d.value = some (body d) ↔ d.ok := by
  rw [okIff]
  unfold rustPrepare body Deposit.entry
  cases d.kind <;> cases f : nonzero (fields d).fp <;> cases t : nonzero (fields d).tag <;>
    simp [rustConstructor, Allowed, preparedBytes, rustCoinEntry, rustDataEntry, rustReserve,
      commitEntry, dataEntry, nodeReserve] <;> omega

theorem fieldsOfFrame {w : Wire} (octets : Octets w) (h : goFrame w = true)
    (k : Kind) (v : Nat) :
    ∃ d : Deposit, d.kind = k ∧ d.value = v ∧ fields d = goFields w ∧ d.payload = w := by
  obtain ⟨f,s,n,t⟩ := decodedWidths h
  obtain ⟨fp,hf⟩ := asArray f (octetSlice octets _ _)
  obtain ⟨salt,hs⟩ := asArray s (octetSlice octets _ _)
  obtain ⟨note,hn⟩ := asArray n (octetSlice octets _ _)
  obtain ⟨tag,ht⟩ := asArray t (octetSlice octets _ _)
  let d : Deposit := ⟨k,fp,salt,note,tag,v⟩
  have e : fields d = goFields w := by simp only [fields,d,hf,hs,hn,ht]
  exact ⟨d,rfl,rfl,e, by rw [← preparedBytes, e, reconstruct h]⟩

theorem decodeDeposit (d : Deposit) : goFields d.payload = fields d := by
  rw [← preparedBytes]
  exact roundTrip (typedWidths d)

theorem parseDeposit (d : Deposit) :
    goParse d.kind d.payload (some (d.value : Int)) = .ok ↔ d.ok := by
  rw [← preparedBytes, preparedParse (typedWidths d), okIff]
  simp [Int.ofNat_inj]

def Represents (k : Kind) (w : Wire) (a : Option Int) (d : Deposit) :=
  d.kind = k ∧ d.payload = w ∧ a = some (d.value : Int) ∧ d.ok

theorem acceptedIff {w} (bytes : Octets w) (k : Kind) (a : Option Int) :
    goParse k w a = .ok ↔ ∃ d, Represents k w a d := by
  constructor
  · intro accepted
    obtain ⟨h,f,t,v,r,u⟩ := (parseIff k w a).mp accepted
    obtain ⟨d,kd,vd,e,p⟩ := fieldsOfFrame bytes h k v
    exact ⟨d,kd,p,by rw [vd,r],(okIff d).mpr (by rw [e,kd,vd]; exact ⟨f,t,u⟩)⟩
  · rintro ⟨d,rfl,rfl,rfl,h⟩
    exact (parseDeposit d).mpr h

theorem representsUnique {k w a} {d e : Deposit}
    (hd : Represents k w a d) (he : Represents k w a e) : d = e := by
  have same := hd.1.trans he.1.symm
  have v : d.value = e.value := by
    have := hd.2.2.1.symm.trans he.2.2.1
    simpa only [Option.some.injEq,Int.ofNat_inj] using this
  exact payloadUnique (by unfold Deposit.entry; rw [same]) v (hd.2.1.trans he.2.1.symm)

-- No claim that arbitrary public fields have a secret preimage. The
-- preparation boundary already supplies both an encrypted note and tag.
theorem acceptedPrepared {k w a} (bytes : Octets w) (accepted : goParse k w a = .ok) :
    ∃ d, Represents k w a d ∧ rustPrepare k (fields d) d.value = some (body d) ∧
      (∀ e, Represents k w a e → e = d) := by
  obtain ⟨d,r⟩ := (acceptedIff bytes k a).mp accepted
  exact ⟨d,r,by rw [← r.1]; exact (preparedIff d).mpr r.2.2.2,
    fun _ h => representsUnique h r⟩

theorem submitted (d : Deposit) (h : d.ok) {cost limit} (fundedGas : cost ≤ limit) :
    rustPrepare d.kind (fields d) d.value = some (body d) ∧
    goWrite (fields d) = some d.payload ∧
    goPool (some d.entry) d.payload (some (d.value : Int)) = .ok ∧
    goState (some d.entry) d.payload (some (d.value : Int)) (some cost) limit = .ok ∧
    goFields d.payload = fields d ∧ rustNote d.payload = rawBytes d.note := by
  have entry : d.entry = destination d.kind := by
    unfold Deposit.entry
    cases d.kind <;> rfl
  have pool : goPool (some d.entry) d.payload (some (d.value : Int)) = .ok := by
    rw [entry, poolRoute]
    exact (parseDeposit d).mpr h
  refine ⟨(preparedIff d).mpr h, ?_, pool, (gatesAgree _ _ _ fundedGas).trans pool, decodeDeposit d, ?_⟩
  · rw [goEncoder (typedWidths d), ((okIff d).mp h).2.1, preparedBytes, if_pos rfl]
  · rw [← preparedBytes]
    exact noteRoundTrip (typedWidths d)

#print axioms typedBytes
#print axioms octetAppend
#print axioms octetSlice
#print axioms payloadOctets
#print axioms asArray
#print axioms nonzeroIff
#print axioms okIff
#print axioms preparedIff
#print axioms fieldsOfFrame
#print axioms decodeDeposit
#print axioms parseDeposit
#print axioms acceptedIff
#print axioms representsUnique
#print axioms acceptedPrepared
#print axioms submitted

end Ghost.CommitBody

import PaymentProof

namespace Ghost.PaymentBridge
open Layers

variable {F : Type} {o : Ops F} {c : Signed.Checks F} {key : List Nat}
  {verify : Registry.Verifier} {n : Nat} {rescue : Bool} {r : Registry.Root}
  {ps : List Registry.Payment} {p : Child F Signed.Content}

def Sound (o : Ops F) (c : Signed.Checks F) (key : List Nat) (verify : Registry.Verifier) :=
  ∀ network xs, verify network xs = true → ∃ p, ProofAt o c key network xs p

theorem legalRoot (h : Registry.Covered verify n rescue r ps) : legal r.items := by
  unfold legal
  rw [h.payload,List.length_map]
  exact ⟨h.nonempty,h.count⟩

theorem count (h : Registry.Covered verify n rescue r ps)
    (ok : ProofAt o c key n r.items p) :
    p.items.length = ps.length ∧ ps.length ≤ 7424 := by
  obtain ⟨bound,eq,_⟩ := ordered (legalRoot h) ok
  rw [h.payload,List.length_map] at bound
  rw [eq,List.length_map,h.payload,List.length_map]
  exact ⟨rfl,bound⟩

theorem sameIndex (h : Registry.Covered verify n rescue r ps)
    (ok : ProofAt o c key n r.items p) (i : Nat) (hi : i < ps.length) :
    r.items[i]? = some (Registry.node ps[i]) ∧
    p.items[i]? = some (encode (Registry.node ps[i])) ∧
    (RootWire.request .payment key (raw n r.items)).bind (fun d => d.items[i]?) =
      some (row (Registry.node ps[i])) := by
  have target := (h.keys ps[i] (List.getElem_mem hi)).1.1
  have atRoot := (Registry.forEach (Registry.coverage.mpr h) i hi).1
  rw [target] at atRoot
  refine ⟨atRoot,?_,?_⟩
  · rw [(ordered (legalRoot h) ok).2.1,List.getElem?_map,atRoot]; rfl
  · rw [parseFrame (legalRoot h) (selected ok)]
    change (r.items.map row)[i]? = _
    rw [List.getElem?_map,atRoot]; rfl

structure AtPayment (c : Signed.Checks F) (r : Registry.Root) (rescue : Bool)
    (x : Registry.Payment) : Prop where
  live : Registry.Authorized rescue x
  current : r.snapshot x.carried.account = x.recorded
  signed : ∃ tr : Signed.Bytes, tr.length = 64 ∧ tr.take 32 = word 32 x.recorded ∧
    c.signature tr (tr ++ ([0,11] ++ Signed.contextTag ++ word 32 x.hash))

theorem checked (h : Registry.Covered verify n rescue r ps)
    (ok : ProofAt o c key n r.items p) (x : Registry.Payment) (mem : x ∈ ps) :
    AtPayment c r rescue x := by
  obtain ⟨active,now⟩ := h.keys x mem
  have inside : x.carried ∈ r.items := h.payload.symm ▸ List.mem_map_of_mem mem
  obtain ⟨_,tr,len,matchKey,auth⟩ := (ordered (legalRoot h) ok).2.2 _ inside
  obtain ⟨k,m⟩ := Registry.nodeEq.mp active.1
  refine ⟨active,now,tr,len,?_,?_⟩
  · rw [k]; exact matchKey.symm
  · rw [←m]; exact auth

theorem sameLiveKey {a b} (one : AtPayment c r rescue a) (two : AtPayment c r rescue b)
    (address : a.carried.account = b.carried.account) :
    a.recorded = b.recorded ∧ a.carried.key = b.carried.key := by
  have eq := one.current.symm.trans ((congrArg r.snapshot address).trans two.current)
  exact ⟨eq, (Registry.nodeEq.mp one.live.1).1.symm.trans
    (eq.trans (Registry.nodeEq.mp two.live.1).1)⟩

theorem selectedScheme {x} (ok : AtPayment c r false x) :
    x.scheme = 1 ∧ x.declared = 1 := by
  have active := ok.live
  have one : x.scheme = 1 := by simpa using active.2.2.2
  exact ⟨one,active.2.2.1.trans one⟩

theorem afterCutoff {x height limit} (ok : AtPayment c r (Registry.live (some limit) height) x)
    (cut : limit ≤ height) : x.scheme = 1 ∧ x.declared = 1 := by
  have stop : Registry.live (some limit) height = false := by
    simp [Registry.live,Nat.not_lt.mpr cut]
  rw [stop] at ok
  exact selectedScheme ok

theorem allPayments {events : List Registry.Event} (sound : Sound o c key verify)
    (process : Registry.process verify n rescue events = true)
    (nonempty : Registry.payments events ≠ []) :
    ∃ r p, Registry.roots events = [r] ∧ r.chain = n ∧
      ProofAt o c key n r.items p ∧
      p.items.length = (Registry.payments events).length ∧ p.items.length ≤ 7424 ∧
      p.items = (Registry.payments events).map (fun x => encode (Registry.node x)) ∧
      ∀ x ∈ Registry.payments events, AtPayment c r rescue x := by
  rcases Registry.oneRoot process with ⟨_,none⟩ | ⟨root,only,cov⟩
  · exact (nonempty none).elim
  obtain ⟨proof,ok⟩ := sound n root.items cov.attested
  obtain ⟨len,bound⟩ := count cov ok
  refine ⟨root,proof,only,cov.network,ok,len,len.symm ▸ bound,?_,checked cov ok⟩
  rw [(ordered (legalRoot cov) ok).2.1,cov.payload,List.map_map]
  exact List.map_congr_left (fun x hx => congrArg encode (cov.keys x hx).1.1)

theorem fullCoverage {events : List Registry.Event} (sound : Sound o c key verify)
    (process : Registry.process verify n rescue events = true)
    (i : Nat) (hi : i < (Registry.payments events).length) :
    let x := (Registry.payments events)[i]
    ∃ r p, Registry.roots events = [r] ∧ r.chain = n ∧
      ProofAt o c key n r.items p ∧ AtPayment c r rescue x ∧
      r.items[i]? = some (Registry.node x) ∧
      p.items[i]? = some (encode (Registry.node x)) ∧
      (RootWire.request .payment key (raw n r.items)).bind (fun d => d.items[i]?) =
        some (row (Registry.node x)) := by
  rcases Registry.oneRoot process with ⟨_,none⟩ | ⟨root,only,cov⟩
  · simp [none] at hi
  obtain ⟨proof,ok⟩ := sound n root.items cov.attested
  exact ⟨root,proof,only,cov.network,ok,checked cov ok _ (List.getElem_mem hi),sameIndex cov ok i hi⟩

theorem noExtra {events : List Registry.Event} (sound : Sound o c key verify)
    (process : Registry.process verify n rescue events = true) :
    (Registry.payments events).length ≤ 7424 := by
  by_cases none : Registry.payments events = []
  · simp [none]
  obtain ⟨_,_,_,_,_,len,bound,_⟩ := allPayments sound process none
  rwa [len] at bound

end Ghost.PaymentBridge

#print axioms Ghost.PaymentBridge.legalRoot
#print axioms Ghost.PaymentBridge.count
#print axioms Ghost.PaymentBridge.sameIndex
#print axioms Ghost.PaymentBridge.checked
#print axioms Ghost.PaymentBridge.sameLiveKey
#print axioms Ghost.PaymentBridge.selectedScheme
#print axioms Ghost.PaymentBridge.afterCutoff
#print axioms Ghost.PaymentBridge.allPayments
#print axioms Ghost.PaymentBridge.fullCoverage
#print axioms Ghost.PaymentBridge.noExtra

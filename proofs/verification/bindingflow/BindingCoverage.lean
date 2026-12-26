import BindingNonce

namespace Ghost.BindingFlow

open Ghost.Registry (Covered Root Verifier Authorized)
open Ghost.PaymentBridge (Sound ProofAt AtPayment)
open Ghost.Layers (Ops Child)

def batch (digest : Hash) (verify : Verifier) (network : Nat) (rescue : Bool)
    (root : Root) (n : Nonces) (rs : List Row) :=
  Registry.accept verify network rescue root (rs.map (payment digest)) &&
    check network n rs

structure Admitted (digest : Hash) (verify : Verifier) (network : Nat) (rescue : Bool)
    (root : Root) (n : Nonces) (rs : List Row) : Prop where
  covered : Covered verify network rescue root (rs.map (payment digest))
  ordered : valid network n rs

variable {digest : Hash} {verify : Verifier} {network : Nat} {rescue : Bool}
    {root : Root} {n : Nonces} {rs : List Row}

theorem batchIff : batch digest verify network rescue root n rs = true ↔
    Admitted digest verify network rescue root n rs := by
  rw [batch,Bool.and_eq_true,Registry.coverage,checkIff]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.covered,h.ordered⟩⟩

variable (ok : Admitted digest verify network rescue root n rs)
include ok

theorem nonempty : 0 < rs.length := by simpa using ok.covered.nonempty

theorem orderedKeys (r : Row) (mem : r ∈ rs) :
    Authorized rescue (payment digest r) ∧
    root.snapshot r.order.payer.toNat = r.storedKey := by
  exact ok.covered.keys _ (List.mem_map_of_mem mem)

theorem projected : root.items = rs.map (fun r => (payment digest r).carried) := by
  simpa [Function.comp_def] using ok.covered.payload

theorem unchanged (a b : Row) (ha : a ∈ rs) (hb : b ∈ rs)
    (same : a.order.payer = b.order.payer) :
    a.key = b.key ∧ a.storedKey = b.storedKey := by
  obtain ⟨l,one⟩ := orderedKeys ok a ha
  obtain ⟨r,two⟩ := orderedKeys ok b hb
  rw [same] at one
  have eq := one.symm.trans two
  exact ⟨(identity l).1.trans (eq.trans (identity r).1.symm),eq⟩

theorem gasRoom (r : Row) (mem : r ∈ rs) :
    r.order.network = network ∧ charge r ≤ r.order.limit := by
  obtain ⟨a,b,h⟩ := List.append_of_mem mem
  have hp := atPosition (a := a) (r := r) (b := b) (h ▸ ok.ordered)
  exact ⟨hp.1,hp.2.2.2⟩

theorem slot (base : Nat) (i : Nat) (hi : i < rs.length) :
    root.items[i]? = some ⟨rs[i].order.payer.toNat,rs[i].storedKey,digest rs[i].order⟩ ∧
    rs[i].order.network = network ∧
    rs[i].order.declared = rs[i].storedScheme ∧
    BlockSettlement.cost (transfer base rs[i]) = charge rs[i] := by
  have mem := List.getElem_mem hi
  have id := identity (orderedKeys ok rs[i] mem).1
  have room := gasRoom ok rs[i] mem
  refine ⟨?_,room.1,id.2.2.2,exactCharge base room.2⟩
  rw [projected ok,List.getElem?_map,List.getElem?_eq_getElem hi]
  simp [payment,id.1,id.2.2.1]

variable {F : Type} {o : Ops F} {c : Signed.Checks F} {key : List Nat}

theorem signedBatch (sound : Sound o c key verify) :
    ∃ p : Child F Signed.Content,
      ProofAt o c key network root.items p ∧ p.items.length = rs.length ∧
      rs.length ≤ 7424 ∧ (∀ i (hi : i < rs.length),
        AtPayment c root rescue (payment digest rs[i]) ∧
        p.items[i]? = some (PaymentBridge.encode (Registry.node (payment digest rs[i]))) ∧
        (RootWire.request .payment key (PaymentBridge.raw network root.items)).bind
          (fun d => d.items[i]?) =
            some (PaymentBridge.row (Registry.node (payment digest rs[i])))) := by
  obtain ⟨p,proof⟩ := sound _ _ ok.covered.attested
  obtain ⟨eq,le⟩ := PaymentBridge.count ok.covered proof
  rw [List.length_map] at eq le
  refine ⟨p,proof,eq,le,?_⟩
  intro i hi
  have hp : i < (rs.map (payment digest)).length := by simpa using hi
  have index := PaymentBridge.sameIndex ok.covered proof i hp
  simp only [List.getElem_map] at index
  exact ⟨PaymentBridge.checked ok.covered proof _
    (List.mem_map_of_mem (List.getElem_mem hi)),index.2⟩

theorem ordinary (stop : rescue = false) (r : Row) (mem : r ∈ rs) :
    r.order.declared = 1 ∧ charge r = 42024 := by
  rcases chargeCases (orderedKeys ok r mem).1 with yes | ⟨live,_⟩
  · exact yes
  · simp [stop] at live

#print axioms batchIff
#print axioms nonempty
#print axioms orderedKeys
#print axioms projected
#print axioms unchanged
#print axioms gasRoom
#print axioms slot
#print axioms signedBatch
#print axioms ordinary

end Ghost.BindingFlow

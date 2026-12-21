import BundleCertificate

namespace Ghost.Grouped
open Opening

theorem rowBytes (x : Packet) : body x = List.ofFn (coinLayout.fields x) ++ digest x := by
  have h : Frame.fields (packet x) = List.ofFn (coinLayout.fields x) :=
    List.append_cancel_left (Frame.embeddedBytes (Frame.coinSource x)).2
  exact congrArg (· ++ digest x) h

theorem rowByte (x : Packet) (i : Nat) (hi : i < coinLayout.count) :
    (body x)[i]?.getD 0 = x.publicAt coinRoute i := by
  rw [rowBytes,List.getElem?_append_left (by rw [List.length_ofFn]; exact hi),
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn]
  rfl

theorem chainSlot (x : Packet) (i : Fin 8) :
    (body x)[i.val]?.getD 0 = (x.network ⟨i.val,by omega⟩).val := by
  rw [rowByte _ _ (Nat.lt_of_lt_of_le i.isLt (by decide)),Packet.publicAt,
    show coinRoute i.val = .network i.val by simpa using coinChainRoute i,
    Packet.value,dif_pos (by omega)]

theorem constants (x : Packet) : (body x)[8]?.getD 0 = 0 ∧
    (body x)[9]?.getD 0 = 2 ∧ (body x)[43]?.getD 0 = 2 := by
  rw [rowByte x 8 (by decide),rowByte x 9 (by decide),rowByte x 43 (by decide)]
  exact ⟨rfl,rfl,rfl⟩

theorem headerSlot (n : Nat) (i : Fin 8) :
    (RootWire.head n)[i.val]?.getD 0 = digit n 8 i.val := by
  rw [RootWire.head,RootWire.idBytes,List.getElem?_append_left (by rw [List.length_ofFn]; exact i.isLt),
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),List.getElem_ofFn]
  rfl

variable {F : Type} {o : Layers.Ops F} {K : Opening.Hash} {step : Fold F}
    {p : Layers.Child F Row} {n : Nat} {xs : List Packet} {x : Packet}

def onNetwork (n : Nat) (x : Packet) :=
  ∀ i : Fin 8, (x.network ⟨i.val,by omega⟩).val = digit n 8 i.val

theorem matchesHeader (h : scope o (body x) = header o n) : onNetwork n x := by
  intro i
  have e := congrFun h ⟨i.val,Nat.lt_trans i.isLt (by decide)⟩
  simp only [scope,header,if_pos (show i.val < 10 by omega),chainSlot,headerSlot] at e
  exact o.inj _ _ (Nat.lt_trans (x.network _).isLt (by decide))
    (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 256)) (by decide)) e

theorem allOnNetwork (size : xs.length ≤ Layers.capacity) (h : Matches o K step p n xs)
    (mem : x ∈ xs) : onNetwork n x := matchesHeader (eachPacket size h _ mem).1

theorem oneChain {m} (a : n < 2^64) (b : m < 2^64)
    (u : onNetwork n x) (v : onNetwork m x) : n = m := by
  have same : (fun i : Fin 8 => digit n 8 i.val) = (fun i : Fin 8 => digit m 8 i.val) :=
    funext fun i => (u i).symm.trans (v i)
  exact RootWire.chainExact a b (congrArg (fun d => List.ofFn d ++ [0,2,2]) same)

end Ghost.Grouped

#print axioms Ghost.Grouped.rowBytes
#print axioms Ghost.Grouped.rowByte
#print axioms Ghost.Grouped.chainSlot
#print axioms Ghost.Grouped.constants
#print axioms Ghost.Grouped.headerSlot
#print axioms Ghost.Grouped.matchesHeader
#print axioms Ghost.Grouped.allOnNetwork
#print axioms Ghost.Grouped.oneChain

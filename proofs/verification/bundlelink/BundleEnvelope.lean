import BatchReceipt

namespace Ghost.Grouped
open Opening

/-- Index a byte of a bundled reveal in an ordinary envelope, omitting its
    type and proof. The version and chain are still in the body. -/
def envelopeOffset (j : Nat) := 1 + j + if j < 190 then 0 else sizeProof

/-- Position of the same byte in the public verifier row. -/
def rowOffset (j : Nat) :=
  if j < 2 then 8 + j else if j < 10 then j - 2 else
  if j < 42 then j + 69 else if j < 74 then j + 5 else j + 37

def compact (x : Packet) :=
  List.ofFn fun i : Fin Bundle.bodyBytes => x.byte (envelopeOffset i.val)

def extract (r : Row) :=
  List.ofFn fun i : Fin Bundle.bodyBytes => r[rowOffset i.val]?.getD 0

theorem fieldOffsets : ∀ i : Fin 576,
    coinRoute (rowOffset (10 + i.val)) = .envelope (envelopeOffset (10 + i.val)) := by
  decide +kernel

theorem range (i : Fin Bundle.bodyBytes) :
    rowOffset i.val < coinLayout.count ∧ envelopeOffset i.val < coinLength ∧
    (envelopeOffset i.val < nodeProof ∨ nodeNote ≤ envelopeOffset i.val) := by
  have := i.isLt
  change i.val < 586 at this
  change rowOffset i.val < 623 ∧ envelopeOffset i.val < 1638987 ∧
    (envelopeOffset i.val < 191 ∨ 1638591 ≤ envelopeOffset i.val)
  unfold rowOffset envelopeOffset sizeProof
  repeat' first | (solve | omega) | split

variable {x : Packet}

theorem version (h : Header x coinType coinVersion) : x.byte 1 = 0 ∧ x.byte 2 = 2 := by
  have ver := h.2.1
  change (0 * 256 + x.byte 1) * 256 + x.byte 2 = 2 at ver
  omega

theorem oneByte (h : Header x coinType coinVersion) (j : Fin Bundle.bodyBytes) :
    (body x)[rowOffset j.val]?.getD 0 = x.byte (envelopeOffset j.val) := by
  obtain ⟨j,b⟩ := j
  change j < 586 at b
  by_cases small : j < 2
  · have z : j = 0 ∨ j = 1 := by omega
    rcases z with rfl | rfl
    · exact (constants x).1.trans (version h).1.symm
    · exact (constants x).2.1.trans (version h).2.symm
  by_cases chain : j < 10
  · let i : Fin 8 := ⟨j-2,by omega⟩
    have left : rowOffset j = i.val := by simp only [rowOffset,if_neg small,if_pos chain,i]
    have right : envelopeOffset j = nodeChain + i.val := by
      simp only [envelopeOffset,if_pos (show j < 190 by omega),nodeChain,i]
      omega
    change (body x)[rowOffset j]?.getD 0 = x.byte (envelopeOffset j)
    rw [left,right,chainSlot,h.2.2 i]
  · have route := fieldOffsets ⟨j-10,by omega⟩
    simp only [Nat.add_sub_of_le (Nat.le_of_not_lt chain)] at route
    rw [rowByte x _ (range ⟨j,b⟩).1,Packet.publicAt,route]
    rfl

theorem reconstruct (h : Header x coinType coinVersion) : extract (body x) = compact x :=
  congrArg List.ofFn (funext (oneByte h))

theorem recoverWitness {K u} (h : realizes K x u) :
    extract (body x) = compact u.packet := by
  rw [← h.2.1]
  exact reconstruct h.1.proof.1

theorem recoverAll {K xs us} (h : Pairs K xs us) :
    (xs.map body).map extract = us.map (fun u => compact u.packet) := by
  induction h with
  | empty => rfl
  | next first _ ih => rw [List.map_cons,List.map_cons,List.map_cons,recoverWitness first,ih]

end Ghost.Grouped

#print axioms Ghost.Grouped.fieldOffsets
#print axioms Ghost.Grouped.range
#print axioms Ghost.Grouped.version
#print axioms Ghost.Grouped.oneByte
#print axioms Ghost.Grouped.reconstruct
#print axioms Ghost.Grouped.recoverWitness
#print axioms Ghost.Grouped.recoverAll

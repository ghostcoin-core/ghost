import RoutedFrame

namespace Ghost.Frame

variable {k j : Intent} {l r : Opening.Layout} {x y : Opening.Packet} {a b : Octets}

theorem sameMessage (left : Routed k l x a) (right : Routed j r y b) :
    l.message x = r.message y ↔ a = b := by
  obtain ⟨u,one⟩ := embeddedBytes left.compatible
  obtain ⟨v,two⟩ := embeddedBytes right.compatible
  rw [← one,← two,exactBytes u v,left.bytes,right.bytes]

theorem sameIntent (left : Routed k l x a) (right : Routed j r y b) (same : a = b) : k = j := by
  have u := (embeddedBytes left.compatible).1
  have v := (embeddedBytes right.compatible).1
  have eq := adapterUnique u v (left.bytes.trans (same.trans right.bytes.symm))
  exact congrArg Packet.purpose eq

theorem sameArguments {K t u} (left : Routed k l x a) (right : Routed j r y b)
    (one : Opening.Bound K l x t) (two : Opening.Bound K r y u)
    (bind : Opening.Agrees K (l.message x) (r.message y)) :
    x.binding = y.binding ↔ a = b := by
  rw [Opening.bindingDigest left.fits one,Opening.bindingDigest right.fits two,
    ← sameMessage left right]
  exact ⟨bind,congrArg K⟩

theorem intentBound {K t u} (left : Routed k l x a) (right : Routed j r y b)
    (one : Opening.Bound K l x t) (two : Opening.Bound K r y u)
    (bind : Opening.Agrees K (l.message x) (r.message y))
    (eq : x.binding = y.binding) : k = j ∧ a = b := by
  have same := (sameArguments left right one two bind).mp eq
  exact ⟨sameIntent left right same,same⟩

theorem releaseDiffers {x y : Opening.Packet}
    (release : x.byte Opening.nodePurpose = Opening.nodeRelease)
    (revoke : y.byte Opening.nodePurpose = Opening.nodeRevoke) :
    Opening.dataLayout.message x ≠ Opening.dataLayout.message y := by
  intro h
  have absurd := sameIntent (publishRoute release) (withdrawRoute revoke)
    ((sameMessage (publishRoute release) (withdrawRoute revoke)).mp h)
  contradiction

def sample (q : Intent) (n : Nat) : Packet :=
  ⟨q,⟨List.replicate 8 n,List.replicate 2 n,List.replicate 32 n⟩,
    (layout q).widths.map (fun size => List.replicate size n)⟩

theorem sampleFits (q : Intent) (n : Nat) : Valid (sample q n) := by
  simp [sample,Valid,Network.fits,List.map_map,Function.comp_def]

theorem sampleIgnoresNoField (q : Intent) (n : Nat) :
    readPacket q (fields (sample q n)) = sample q n := readBack (sampleFits q n)

theorem exampleData :
    (wire (sample .publish 0)).head? = some 2 ∧
    (wire (sample .withdraw 0)).head? = some 3 ∧
    (wire (sample .attest 0)).take 2 = [2,2] := by decide +kernel

end Ghost.Frame

#print axioms Ghost.Frame.sameMessage
#print axioms Ghost.Frame.sameIntent
#print axioms Ghost.Frame.sameArguments
#print axioms Ghost.Frame.intentBound
#print axioms Ghost.Frame.releaseDiffers
#print axioms Ghost.Frame.sampleFits
#print axioms Ghost.Frame.sampleIgnoresNoField
#print axioms Ghost.Frame.exampleData

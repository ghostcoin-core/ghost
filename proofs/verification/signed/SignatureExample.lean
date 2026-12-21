import ApprovedInput
import NonemptyLayer

namespace Ghost.Signed
open Layers

def tx : Content := ⟨List.replicate 20 7,List.replicate 32 9,List.replicate 32 43⟩
def publicDigest : Bytes := List.replicate 64 9

/-- A fixture predicate on one exact input. No signature is generated. -/
def exampleChecks : Checks Int :=
  ⟨fun d bytes i => d i + bytes.length,
    fun tr raw => tr = publicDigest ∧ raw = payload publicDigest tx.message⟩

def packet : Child Int Content :=
  ⟨0,⟨fun _ => 17,fun _ => 0,fun _ => 84,1⟩,[tx]⟩

theorem repeatBytes {k : Nat} (small : k < 256) (n : Nat) :
    bounded (List.replicate n k) := by
  intro x mem
  have eq : x = k := (List.mem_replicate.mp mem).2
  exact eq.symm ▸ small

theorem defined : WellFormed tx :=
  ⟨rfl,rfl,rfl,repeatBytes (by decide) 20,repeatBytes (by decide) 32,repeatBytes (by decide) 32⟩

theorem packed : fourLanes tx.key publicDigest := by
  intro j j4 k k4
  have l : 8*j+2*k < 32 := by omega
  have h : 8*j+2*k+1 < 32 := by omega
  have pt (n i : Nat) (le : i < n) : atByte (List.replicate n 9) i = 9 := by
    simp [atByte,le]
  unfold pair tx publicDigest
  rw [pt 32 _ l,pt 32 _ h,pt 64 _ (by omega),pt 64 _ (by omega)]

theorem input : slotOK exampleChecks tx :=
  ⟨defined,publicDigest,rfl,repeatBytes (by decide) 64,packed,rfl,rfl⟩

theorem signedChunk : Chunk decimal (pipeline exampleChecks) packet := by
  refine ⟨(1,tx) :: List.replicate 31 (0,tx),1,by decide,⟨rfl,packRows decimal 1 31,?_⟩,rfl,rfl⟩
  refine .more input ?_
  apply ignoreCopies decimal
  exact fun _ _ => input

theorem signedGroup : Group decimal (pipeline exampleChecks) packet := by
  refine ⟨(1,packet) :: List.replicate 7 (0,packet),1,by decide,
    ⟨rfl,packRows decimal 1 7,?_⟩,rfl,rfl⟩
  refine .more ⟨rfl,signedChunk,rfl,fun _ => rfl⟩ ?_
  apply ignoreCopies decimal
  exact fun _ _ => ⟨rfl,signedChunk,decimal.skip _,fun _ => decimal.skip _⟩

theorem signedCollection : Collection decimal (pipeline exampleChecks) packet := by
  refine ⟨(1,packet) :: List.replicate 28 (0,packet),1,by decide,
    ⟨rfl,packRows decimal 1 28,?_⟩,rfl,rfl⟩
  refine .more ⟨rfl,signedGroup,rfl,fun _ => rfl⟩ ?_
  apply ignoreCopies decimal
  exact fun _ _ => ⟨rfl,signedGroup,decimal.skip _,fun _ => decimal.skip _⟩

theorem signedWrapper : Wrapped decimal (pipeline exampleChecks) packet := by
  refine ⟨[(1,packet)],1,by decide,⟨rfl,packRows decimal 1 0,?_⟩,rfl,rfl⟩
  exact .more ⟨rfl,signedCollection,rfl,fun _ => rfl⟩ .done

theorem activeInput : authorized exampleChecks tx :=
  authorizedSlot exampleChecks
    (((wrapped decimal _ signedWrapper).scope tx (by simp [packet])).2)

end Ghost.Signed

#print axioms Ghost.Signed.repeatBytes
#print axioms Ghost.Signed.defined
#print axioms Ghost.Signed.packed
#print axioms Ghost.Signed.input
#print axioms Ghost.Signed.signedChunk
#print axioms Ghost.Signed.signedGroup
#print axioms Ghost.Signed.signedCollection
#print axioms Ghost.Signed.signedWrapper
#print axioms Ghost.Signed.activeInput

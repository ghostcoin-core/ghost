import FrameReader
import Binding

namespace Ghost.Frame

def sources (l : Opening.Layout) :=
  List.ofFn (fun i : Fin 5 => l.atByte (42 + i.val))

def received (l : Opening.Layout) (x : Opening.Packet) :=
  List.ofFn (l.fields x)

def embedded (k : Intent) (l : Opening.Layout) (x : Opening.Packet) :=
  readPacket k (received l x)

theorem readSources {l : Opening.Layout} (x : Opening.Packet) (room : 47 ≤ l.count) :
    ((received l x).drop 42).take 5 = (sources l).map x.value := by
  apply List.ext_getElem
  · simp only [received,sources,List.length_take,List.length_map,List.length_drop,List.length_ofFn]
    omega
  · intro i _ _
    simp only [received,sources,List.getElem_take,List.getElem_drop,List.getElem_ofFn,
      List.getElem_map]
    rfl

def Compatible (k : Intent) (l : Opening.Layout) (x : Opening.Packet) :=
  (header k).length = 5 ∧ 47 ≤ l.count ∧ l.count = (layout k).size ∧
  l.tag = frameTag k ∧ (sources l).map x.value = header k

theorem coinSource (x : Opening.Packet) : Compatible .payment Opening.coinLayout x := by
  have h : sources Opening.coinLayout = [1,2,2,1,1].map Opening.Source.constant := by decide +kernel
  exact ⟨rfl,by decide,rfl,rfl,by rw [h]; rfl⟩

theorem holdSource (x : Opening.Packet) : Compatible .attest Opening.holdLayout x := by
  have h : sources Opening.holdLayout = [3,1,2,2,4].map Opening.Source.constant := by decide +kernel
  exact ⟨rfl,by decide,rfl,rfl,by rw [h]; rfl⟩

theorem dataSource : sources Opening.dataLayout =
    [Opening.Source.constant 2,.constant 1,.constant 2,.constant 2,.purpose Opening.nodePurpose] := by
  decide +kernel

theorem publishSource {x : Opening.Packet} (h : x.byte Opening.nodePurpose = Opening.nodeRelease) :
    Compatible .publish Opening.dataLayout x := by
  refine ⟨rfl,by decide,rfl,rfl,?_⟩
  rw [dataSource]
  simp only [List.map_cons,List.map_nil,Opening.Packet.value,h]
  rfl

theorem revokeSource {x : Opening.Packet} (h : x.byte Opening.nodePurpose = Opening.nodeRevoke) :
    Compatible .withdraw Opening.dataLayout x := by
  refine ⟨rfl,by decide,rfl,rfl,?_⟩
  rw [dataSource]
  simp only [List.map_cons,List.map_nil,Opening.Packet.value,h,if_true]
  rfl

theorem embeddedBytes {k l x} (ok : Compatible k l x) :
    Valid (embedded k l x) ∧ message (embedded k l x) = l.message x := by
  obtain ⟨length,room,size,tag,fieldsMatch⟩ := ok
  have total : (received l x).length = (layout k).size := by rw [received,List.length_ofFn,size]
  obtain ⟨valid,eq⟩ := readFrame total (by rw [length,readSources x room,fieldsMatch])
  refine ⟨valid,?_⟩
  change frameTag k ++ fields (readPacket k (received l x)) = l.tag ++ received l x
  rw [eq,tag]

end Ghost.Frame

#print axioms Ghost.Frame.readSources
#print axioms Ghost.Frame.coinSource
#print axioms Ghost.Frame.holdSource
#print axioms Ghost.Frame.dataSource
#print axioms Ghost.Frame.publishSource
#print axioms Ghost.Frame.revokeSource
#print axioms Ghost.Frame.embeddedBytes

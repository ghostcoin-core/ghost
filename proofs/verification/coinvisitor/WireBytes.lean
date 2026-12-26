import WireLogs

namespace Ghost.CoinVisitor
open HeaderParse CoinRecovery
open ReceiptRead (part decode Recognized Layout Appended)

def location (d : Bytes) :=
  integer (part d 0 4) * capacity + integer (part d 4 4)

theorem header (mode : Layout) (topics : List Bytes) (d : Bytes) :
    let a := appended (decode mode topics d)
    a.tree = integer (part d 0 4) ∧ a.position = integer (part d 4 4) ∧
      a.leaf = part d 8 32 ∧ insertAt a = location d := by
  cases mode <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem spacing {k ts n mode} (size : Recognized k ts n mode) : 40 ≤ n :=
  (ReceiptRead.slicesFit (ReceiptRead.layoutIff.mpr size)).1

theorem byteWidth {d : Bytes} {i n} (endAt : i+n ≤ d.length) : (part d i n).length = n := by
  simp [part]
  omega

theorem leafLabels {o b r} (seen : Emitted o b r) :
    let a := appended r
    a.tree < capacity ∧ a.position < capacity ∧ a.leaf.length = 32 ∧
    a.note.length = 380 ∧ (∀ salt ∈ a.salt, salt.length = 16) := by
  obtain ⟨j,i,l,m,_,size,rfl⟩ := seen
  have head := header m l.topics l.data
  have width := spacing size
  refine ⟨?_,?_,?_,?_⟩
  · rw [head.1]; exact length_fits (List.length_take_le ..)
  · rw [head.2.1]; exact length_fits (List.length_take_le ..)
  · rw [head.2.2.1]; exact byteWidth width
  · cases m <;> simp [Recognized] at size <;>
      simp [decode,appended,ReceiptRead.head,part,ReceiptRead.noteBytes,ReceiptRead.oldNote,
        ReceiptRead.saltBytes,size]

theorem commitBytes {o b a amount} (seen : Emitted o b (.commit a amount)) :
    ∃ j i l, Origin o b j i l ∧ l.topics = [o.tags.commit] ∧ l.data.length = 468 ∧
      a.tree = integer (part l.data 0 4) ∧ a.position = integer (part l.data 4 4) ∧
      a.leaf = part l.data 8 32 ∧ amount = part l.data 40 32 ∧
      a.note = part l.data 72 380 ∧ a.salt = some (part l.data 452 16) := by
  obtain ⟨j,i,l,mode,source,shape,eq⟩ := seen
  cases mode with
  | commit =>
    cases eq
    exact ⟨j,i,l,source,shape.1,shape.2,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | shortReveal | reveal | policy => contradiction

-- The tag and exact payload width determine which reveal form was read.
-- Only the second topic supplies the spent marker. In particular the
-- value paid out by a reveal is not the value of the new coin.
def SpendAt (o : Inputs) (b : InputBlock) (m p : Nat) :=
  ∃ j i l mode marker, Origin o b j i l ∧
    Recognized o.tags l.topics l.data.length mode ∧ mode ≠ .commit ∧
    l.topics[1]? = some marker ∧ integer marker = m ∧ location l.data = p

theorem secondTopic {k ts n mode} (size : Recognized k ts n mode) (reveal : mode ≠ .commit) :
    ∃ marker, ts[1]? = some marker := by
  cases mode with
  | commit => contradiction
  | reveal | shortReveal =>
    obtain ⟨marker,rfl⟩ := size.2.1
    exact ⟨marker,rfl⟩
  | policy =>
    obtain ⟨marker,rfl⟩ := size.2.2.1
    exact ⟨marker,rfl⟩

theorem markBytes {o b m p} :
    (∃ r, Emitted o b r ∧ (m,p) ∈ addition (lower o r)) ↔ SpendAt o b m p := by
  constructor
  · rintro ⟨r,⟨j,i,l,mode,source,size,rfl⟩,paid⟩
    rw [markerEntry] at paid
    have reveal : mode ≠ .commit := by
      rintro rfl
      exact List.not_mem_nil paid
    obtain ⟨marker,topic⟩ := secondTopic size reveal
    have eq : mark (decode mode l.topics l.data) = some marker := by
      cases mode <;> simp_all only [decode,mark,ReceiptRead.markerSlot,Option.getD_some,ne_eq,
        not_true_eq_false]
    rw [eq] at paid
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp paid)
    exact ⟨j,i,l,mode,marker,source,size,reveal,topic,rfl,(header ..).2.2.2.symm⟩
  · rintro ⟨j,i,l,mode,marker,source,size,reveal,topic,rfl,rfl⟩
    refine ⟨_,⟨j,i,l,mode,source,size,rfl⟩,?_⟩
    rw [markerEntry,(header mode l.topics l.data).2.2.2]
    cases mode <;> simp_all [decode,mark,ReceiptRead.markerSlot]

theorem spentEncoding {o b m p} (seen : SpendAt o b m p) :
    ∃ j i l, Origin o b j i l ∧ l.topics[1]? = some (CoinAdmission.pack 32 m) ∧
      location l.data = p ∧ m < 2^256 := by
  obtain ⟨j,i,l,_,marker,src,_,_,topic,rfl,rfl⟩ := seen
  have width := topicWidth src _ (List.mem_of_getElem? topic)
  exact ⟨j,i,l,src,by rw [fixedWord width,topic],rfl,integer_width (Nat.le_of_eq width)⟩

#print axioms header
#print axioms spacing
#print axioms byteWidth
#print axioms leafLabels
#print axioms commitBytes
#print axioms secondTopic
#print axioms markBytes
#print axioms spentEncoding

end Ghost.CoinVisitor

import ReadLayout

namespace Ghost.ReceiptRead
open HeaderParse

structure HeadBytes where
  tree : Bytes
  position : Bytes
  leaf : Bytes

def HeadBytes.wire (h : HeadBytes) := h.tree ++ h.position ++ h.leaf
def HeadBytes.ok (h : HeadBytes) :=
  h.tree.length = 4 ∧ h.position.length = 4 ∧ h.leaf.length = 32

def HeadBytes.appended (h : HeadBytes) (note : Bytes) (salt : Option Bytes) : Appended :=
  ⟨integer h.tree,integer h.position,h.leaf,note,salt⟩

theorem headWidth {h : HeadBytes} (ok : h.ok) : h.wire.length = 40 := by
  simp only [HeadBytes.wire,List.length_append,ok.1,ok.2.1,ok.2.2]

theorem headNumbers {h : HeadBytes} (ok : h.ok) :
    integer h.tree < 2^32 ∧ integer h.position < 2^32 :=
  ⟨length_fits (Nat.le_of_eq ok.1),length_fits (Nat.le_of_eq ok.2.1)⟩

theorem cut {a b : Bytes} {i n} (c : Bytes) (offset : a.length = i) (width : b.length = n) :
    part (a ++ b ++ c) i n = b := by
  unfold part
  rw [List.append_assoc,← offset,← width,List.drop_left,List.take_left]

theorem lastCut {a b : Bytes} {i n} (offset : a.length = i) (width : b.length = n) :
    part (a ++ b) i n = b := by simpa only [List.append_nil] using cut [] offset width

theorem commonHead {h : HeadBytes} (ok : h.ok) (extra note salt) :
    head (h.wire ++ extra) note salt = h.appended note salt := by
  have t := cut (h.position ++ h.leaf ++ extra) (a := []) rfl ok.1
  have p := cut (h.leaf ++ extra) ok.1 ok.2.1
  have c := cut extra (a := h.tree ++ h.position) (i := 8)
    (by simp only [List.length_append,ok.1,ok.2.1]) ok.2.2
  simp only [List.nil_append,List.length_nil,List.append_assoc] at t p c
  simp only [head,HeadBytes.wire,List.append_assoc,t,p,c,HeadBytes.appended]

theorem commitRead {h : HeadBytes} (ok : h.ok) (k : Tags) (address : Bytes)
    {amount note salt : Bytes} (a : amount.length = 32) (n : note.length = 380) (s : salt.length = 16) :
    coinRecord k ⟨address,[k.commit],h.wire ++ amount ++ note ++ salt⟩ =
      some (.commit (h.appended note (some salt)) amount) := by
  have len := headWidth ok
  have v := cut (note ++ salt) len a
  have b := cut salt (a := h.wire ++ amount) (i := 72) (by simp only [List.length_append,len,a]) n
  have c := lastCut (a := h.wire ++ amount ++ note) (i := 452)
    (by simp only [List.length_append,len,a,n]) s
  apply coinIff.mpr
  refine ⟨.commit,⟨rfl,by simp only [List.length_append,len,a,n,s]⟩,?_⟩
  simp only [List.append_assoc] at v b c
  simp only [decode,List.append_assoc,v,b,c,noteBytes,saltBytes,commonHead ok]

theorem shortRead {h : HeadBytes} (ok : h.ok) {k : Tags} (tag : k.reveal ≠ k.commit)
    (address marker : Bytes) {note party out : Bytes} (n : note.length = 156)
    (p : party.length = 20) (o : out.length = 32) :
    coinRecord k ⟨address,[k.reveal,marker],h.wire ++ note ++ party ++ out⟩ =
      some (.reveal (h.appended (note ++ List.replicate 224 0) none) marker party out) := by
  have len := headWidth ok
  have b := cut (party ++ out) len n
  have t := cut out (a := h.wire ++ note) (i := 196) (by simp only [List.length_append,len,n]) p
  have e := lastCut (a := h.wire ++ note ++ party) (i := 216)
    (by simp only [List.length_append,len,n,p]) o
  apply coinIff.mpr
  refine ⟨.shortReveal,⟨tag,⟨marker,rfl⟩,by simp only [List.length_append,len,n,p,o]⟩,?_⟩
  simp only [List.append_assoc] at b t e
  simp only [decode,List.append_assoc,b,t,e,oldNote,commonHead ok]
  rfl

theorem fullPayload {h : HeadBytes} (ok : h.ok) {mode} (m : mode = Layout.reveal ∨ mode = .policy)
    (tag marker extra : Bytes) {note party out : Bytes} (n : note.length = 380)
    (p : party.length = 20) (o : out.length = 32) :
    decode mode [tag,marker] (h.wire ++ note ++ party ++ out ++ extra) =
      .reveal (h.appended note none) marker party out := by
  have len := headWidth ok
  have b := cut (party ++ out ++ extra) len n
  have t := cut (out ++ extra) (a := h.wire ++ note) (i := 420)
    (by simp only [List.length_append,len,n]) p
  have e := cut extra (a := h.wire ++ note ++ party) (i := 440)
    (by simp only [List.length_append,len,n,p]) o
  simp only [List.append_assoc] at b t e
  rcases m with rfl|rfl <;>
    simp only [decode,List.append_assoc,b,t,e,noteBytes,commonHead ok] <;> rfl

theorem revealRead {h : HeadBytes} (ok : h.ok) {k : Tags} (tag : k.reveal ≠ k.commit)
    (address marker : Bytes) {note party out : Bytes} (n : note.length = 380)
    (p : party.length = 20) (o : out.length = 32) :
    coinRecord k ⟨address,[k.reveal,marker],h.wire ++ note ++ party ++ out⟩ =
      some (.reveal (h.appended note none) marker party out) := by
  apply coinIff.mpr
  refine ⟨.reveal,⟨tag,⟨marker,rfl⟩,by simp only [List.length_append,headWidth ok,n,p,o]⟩,?_⟩
  simpa only [List.append_nil] using
    fullPayload ok (.inl rfl) k.reveal marker [] n p o

theorem policyRead {h : HeadBytes} (ok : h.ok) {k : Tags} (a : k.policy ≠ k.commit)
    (r : k.policy ≠ k.reveal) (address marker : Bytes) {note party out instr : Bytes}
    (n : note.length = 380) (p : party.length = 20) (o : out.length = 32) (i : instr.length = 32) :
    coinRecord k ⟨address,[k.policy,marker],h.wire ++ note ++ party ++ out ++ instr⟩ =
      some (.reveal (h.appended note none) marker party out) := by
  apply coinIff.mpr
  refine ⟨.policy,⟨a,r,⟨marker,rfl⟩,by simp only [List.length_append,headWidth ok,n,p,o,i]⟩,?_⟩
  exact fullPayload ok (.inr rfl) k.policy marker instr n p o

#print axioms headWidth
#print axioms headNumbers
#print axioms cut
#print axioms lastCut
#print axioms commonHead
#print axioms commitRead
#print axioms shortRead
#print axioms fullPayload
#print axioms revealRead
#print axioms policyRead

end Ghost.ReceiptRead

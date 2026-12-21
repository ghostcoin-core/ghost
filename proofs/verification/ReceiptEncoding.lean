import Receipt

/- Typed, post-status receipts with one ordinary log. The gas word is
   four bytes in the selected domain. Only the single-item fixtures
   use the leaf for index zero. -/
namespace Ghost.Opening

def rawBytes {n} (b : Fin n → Fin 256) := List.ofFn (fun i => (b i).val)

-- Only the multi-byte strings and lists below use a length prefix.
-- Success, the transaction type, and single-octet values are inline.
def prefixBytes (base n : Nat) : List Nat :=
  if n < 56 then [base + n]
  else if n < 256 then [base + 56,n]
  else [base + 57,n/256,n%256]

def byteString (xs : List Nat) := prefixBytes 128 xs.length ++ xs
def rlpList (xs : List Nat) := prefixBytes 192 xs.length ++ xs

abbrev Bloom := Fin 256 → Fin 256

def logEncoding (body : LogBody) (topic : Digest) :=
  rlpList (byteString (fixed 20 body.emitter.toNat) ++
    rlpList (byteString (rawBytes topic) ++ byteString (fixed 32 body.marker.toNat)) ++
    byteString body.payload)

def receiptEncoding (body : LogBody) (typ gas : Nat) (b : Bloom) (topic : Digest) :=
  [typ] ++ rlpList ([1] ++ byteString (fixed 4 gas) ++ byteString (rawBytes b) ++
    rlpList (logEncoding body topic))

def singleLeaf (raw : List Nat) :=
  rlpList (byteString [0x20,0x80] ++ byteString raw)

def serialized (u : Use) (p : Location) (b : Bloom) (topic : Digest) :=
  receiptEncoding (logBody u p) (u.packet.byte 0) u.gas b topic

theorem standardType {K u} (a : Verified K u) :
    (u.packet.byte 0 = 80 ∧ u.kind = .coinV2 ∧ u.gas = 26614792) ∨
    (u.packet.byte 0 = 81 ∧ u.kind = .dataV2 ∧ u.gas = 26333252) := by
  obtain ⟨action,packet,witness⟩ := u
  cases action
  · exact .inl ⟨a.1.1,rfl,rfl⟩
  · exact .inr ⟨a.1.1,rfl,rfl⟩
  · exact .inr ⟨a.1.1,rfl,rfl⟩

theorem payloadWidth (u : Use) (p : Location) :
    (logBody u p).payload.length = if u.kind = .coinV2 then 472 else 21 := by
  cases h : u.kind <;> simp only [logBody,h] <;>
    first | exact (payloadLengths u.packet p).1 | exact (payloadLengths u.packet p).2

theorem receiptLengths (u : Use) (p : Location) (b : Bloom) (topic : Digest) :
    let n := if u.kind = .coinV2 then 839 else 384
    (serialized u p b topic).length = n ∧
    (singleLeaf (serialized u p b topic)).length = n+9 := by
  simp only [serialized,singleLeaf,receiptEncoding,byteString,rlpList,logEncoding,
    List.length_append,List.length_cons,List.length_nil,rawBytes,fixed,List.length_ofFn,payloadWidth]
  cases u.kind <;> decide +kernel

theorem stringPayload {x y : List Nat} (length : x.length = y.length)
    (e : byteString x = byteString y) : x = y := by
  unfold byteString at e
  rw [length] at e
  exact List.append_cancel_left e

theorem listPayload {x y : List Nat} (length : x.length = y.length)
    (e : rlpList x = rlpList y) : x = y := by
  unfold rlpList at e
  rw [length] at e
  exact List.append_cancel_left e

theorem logInjective {x y : LogBody} {topic topic' : Digest}
    (size : x.payload.length = y.payload.length)
    (same : logEncoding x topic = logEncoding y topic') : x = y := by
  have core := listPayload (by
    simp only [byteString,rlpList,List.length_append,fixed,rawBytes,List.length_ofFn,size]) same
  have body := List.append_inj core
    (by simp only [byteString,rlpList,List.length_append,fixed,rawBytes,List.length_ofFn])
  have pair := List.append_inj body.1
    (by simp only [byteString,List.length_append,fixed,List.length_ofFn])
  have topics := listPayload (by
    simp only [byteString,List.length_append,fixed,rawBytes,List.length_ofFn]) pair.2
  have second := List.append_inj topics
    (by simp only [byteString,List.length_append,rawBytes,List.length_ofFn])
  have emitter := stringPayload (by simp only [fixed,List.length_ofFn]) pair.1
  have marker := stringPayload (by simp only [fixed,List.length_ofFn]) second.2
  have h₁ := fixedSame (n := 20) x.emitter.isLt y.emitter.isLt emitter
  have h₂ := fixedSame (n := 32) x.marker.isLt y.marker.isLt marker
  have h₃ := stringPayload size body.2
  have addr : x.emitter = y.emitter := BitVec.eq_of_toNat_eq h₁
  have key : x.marker = y.marker := BitVec.eq_of_toNat_eq h₂
  cases x; cases y
  simp only [LogBody.mk.injEq]
  exact ⟨addr,key,h₃⟩

theorem sameBytesLog {x y : LogBody} {t z g k : Nat} {b c : Bloom} {a d : Digest}
    (length : x.payload.length = y.payload.length)
    (same : receiptEncoding x t g b a = receiptEncoding y z k c d) : x = y := by
  have logs : (logEncoding x a).length = (logEncoding y d).length := by
    simp only [logEncoding,byteString,rlpList,List.length_append,rawBytes,fixed,List.length_ofFn,length]
  have e := List.append_inj same (by rfl)
  have fields := listPayload (by
    simp only [List.length_append,rlpList,byteString,fixed,rawBytes,List.length_ofFn,logs]) e.2
  have split := List.append_inj fields
    (by simp only [List.length_append,byteString,fixed,rawBytes,List.length_ofFn])
  exact logInjective length (listPayload logs split.2)

def singleInput (u : Use) (p : Location) (b : Bloom) (a : Digest) :=
  singleLeaf (serialized u p b a)

private theorem widths {k l : Kind}
    (h : (if k = .coinV2 then 839 else 384) = (if l = .coinV2 then 839 else 384)) :
    (if k = .coinV2 then 472 else 21) = (if l = .coinV2 then 472 else 21) := by
  cases k <;> cases l <;> first | rfl | contradiction

theorem rootNotice {K : Hash} {u v : Use} {p q : Location} {b c : Bloom} {a d : Digest}
    (left : sizedLog u p) (right : sizedLog v q)
    (bind : Agrees K (singleInput u p b a) (singleInput v q c d))
    (same : K (singleInput u p b a) = K (singleInput v q c d)) :
    Request.notice p (.spend u) = Request.notice q (.spend v) := by
  have identical := bind same
  have one := receiptLengths u p b a
  have two := receiptLengths v q c d
  have n := congrArg List.length identical
  unfold singleInput at n identical
  rw [one.2,two.2] at n
  have size := Nat.add_right_cancel n
  have length := one.1.trans (size.trans two.1.symm)
  have payload : (logBody u p).payload.length = (logBody v q).payload.length := by
    rw [payloadWidth,payloadWidth]
    exact widths size
  have body := listPayload (by
    simp only [List.length_append,byteString,length]) identical
  have encoded := stringPayload length (List.append_cancel_left body)
  exact logDeterminesNotice left right (sameBytesLog payload encoded)

end Ghost.Opening
#print axioms Ghost.Opening.standardType
#print axioms Ghost.Opening.payloadWidth
#print axioms Ghost.Opening.receiptLengths
#print axioms Ghost.Opening.stringPayload
#print axioms Ghost.Opening.listPayload
#print axioms Ghost.Opening.logInjective
#print axioms Ghost.Opening.sameBytesLog
#print axioms Ghost.Opening.rootNotice

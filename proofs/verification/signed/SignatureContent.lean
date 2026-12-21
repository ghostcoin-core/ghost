import KeyBytes

namespace Ghost.Signed

structure Content where
  account : Bytes
  key : Bytes
  message : Bytes
deriving DecidableEq

structure WellFormed (x : Content) : Prop where
  account : x.account.length = 20
  key : x.key.length = 32
  message : x.message.length = messageSize
  addressBytes : bounded x.account
  keyBytes : bounded x.key
  messageBytes : bounded x.message

def content (x : Content) := x.account ++ (x.key ++ x.message)

def context := [0,contextTag.length] ++ contextTag

def payload (tr msg : Bytes) := tr ++ (context ++ msg)

theorem transactionDomain :
    context = [0,11,103,104,111,115,116,47,116,120,47,118,49] := by decide

variable {x y : Content}

theorem totalBytes (hx : WellFormed x) : (content x).length = 84 := by
  rw [content,List.length_append,List.length_append,hx.account,hx.key,hx.message]
  rfl

theorem parts (hx : WellFormed x) :
    (content x).take 20 = x.account ∧ ((content x).drop 20).take 32 = x.key ∧
    (content x).drop 52 = x.message := by
  unfold content
  rw [List.take_left' hx.account,List.drop_left' hx.account,List.take_left' hx.key,
    show 52 = 20+32 by decide,←List.drop_drop,List.drop_left' hx.account,List.drop_left' hx.key]
  exact ⟨rfl,rfl,rfl⟩

theorem exactContent (hx : WellFormed x) (hy : WellFormed y)
    (eq : content x = content y) : x = y := by
  obtain ⟨a,b⟩ := List.append_inj eq (hx.account.trans hy.account.symm)
  obtain ⟨k,m⟩ := List.append_inj b (hx.key.trans hy.key.symm)
  cases x
  cases y
  congr

theorem payloadBytes {tr : Bytes} (ok : tr.length = 64) (hx : WellFormed x) :
    (payload tr x.message).length = 109 := by
  rw [payload,List.length_append,List.length_append,ok,hx.message]
  rfl

theorem framed {tr other : Bytes} (a : tr.length = 64) (b : other.length = 64)
    (eq : payload tr x.message = payload other y.message) :
    tr = other ∧ x.message = y.message := by
  obtain ⟨key,msg⟩ := List.append_inj eq (a.trans b.symm)
  exact ⟨key,List.append_cancel_left msg⟩

end Ghost.Signed

#print axioms Ghost.Signed.transactionDomain
#print axioms Ghost.Signed.totalBytes
#print axioms Ghost.Signed.parts
#print axioms Ghost.Signed.exactContent
#print axioms Ghost.Signed.payloadBytes
#print axioms Ghost.Signed.framed

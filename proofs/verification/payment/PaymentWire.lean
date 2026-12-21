import PaymentBytes

namespace Ghost.PaymentBridge
open RootWire

abbrev Rows := List Registry.Binding

def raw (network : Nat) (xs : Rows) := serialize (frame network (xs.map row))

def legal (xs : Rows) := 0 < xs.length ∧ xs.length ≤ 65535

variable {xs ys : Rows} {n m : Nat} {key : List Nat}

theorem widths (xs : Rows) : (xs.map row).map List.length =
    List.replicate xs.length (width .payment) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.map_cons,rowWidth,ih,List.length_cons,List.replicate_succ]

theorem validRows (h : legal xs) : validItems .payment (xs.map row) := by
  unfold legal at h
  unfold validItems
  rw [List.length_map]
  exact ⟨h.1, by omega, widths xs⟩

theorem parseFrame (h : legal xs) (gate : pathGate .payment key = true) :
    request .payment key (raw n xs) = some (frame n (xs.map row)) := by
  rw [request,if_pos gate]
  exact decodeNode (validRows h) n

theorem pathExclusive (h : legal xs) (gate : pathGate .payment key = true) (z : List Nat) :
    request .bundle key z = none := by
  cases a : request .bundle key z with
  | none => rfl
  | some d =>
    have := selected (parseFrame (n := 0) h gate) a
    contradiction

theorem slotAt (h : legal xs) (gate : pathGate .payment key = true)
    (i : Nat) (hi : i < xs.length) :
    (request .payment key (raw n xs)).bind (fun d => d.items[i]?) = some (row xs[i]) := by
  rw [parseFrame h gate]
  change (xs.map row)[i]? = _
  rw [List.getElem?_map,List.getElem?_eq_getElem hi]
  rfl

theorem exactFrame (a : legal xs) (b : legal ys) (sx : canonical xs) (sy : canonical ys)
    (nx : n < 2^64) (my : m < 2^64) (eq : raw n xs = raw m ys) :
    n = m ∧ xs = ys := by
  obtain ⟨net,same⟩ := allItems (validRows a) (validRows b) nx my eq
  exact ⟨net,exactList sx sy same⟩

theorem byteCount (n : Nat) (h : legal xs) : (raw n xs).length = 11 + xs.length * 84 := by
  have eq := lengthFrame (p := .payment) (d := frame n (xs.map row)) ⟨headerLen _,validRows h⟩
  simpa only [raw,frame,List.length_map,bindingBytes,width,publicWidth] using eq

end Ghost.PaymentBridge

#print axioms Ghost.PaymentBridge.widths
#print axioms Ghost.PaymentBridge.validRows
#print axioms Ghost.PaymentBridge.parseFrame
#print axioms Ghost.PaymentBridge.pathExclusive
#print axioms Ghost.PaymentBridge.slotAt
#print axioms Ghost.PaymentBridge.exactFrame
#print axioms Ghost.PaymentBridge.byteCount

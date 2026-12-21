import RootFields
import Identity

namespace Ghost.RootWire
open Frame

def idBytes (chain : Nat) : Octets :=
  List.ofFn (fun i : Fin 8 => Opening.digit chain 8 i.val)

def head (chain : Nat) := idBytes chain ++ [0,2,2]

theorem headerLen (c : Nat) : (head c).length = bindingBytes := by
  simp [head,idBytes,bindingBytes]

theorem headParts (c : Nat) :
    (head c).take 8 = idBytes c ∧ ((head c).drop 8).take 2 = [0,2] ∧ (head c)[10]? = some 2 := by
  have size : (idBytes c).length = 8 := by simp [idBytes]
  refine ⟨List.take_left' size,?_,?_⟩
  · rw [head,List.drop_left' size]
    rfl
  · rw [head,List.getElem?_append_right (by omega),size]
    rfl

theorem chainExact {x y : Nat} (a : x < 2^64) (b : y < 2^64) (eq : head x = head y) : x = y := by
  have ids := (headParts x).1.symm.trans ((congrArg (List.take 8) eq).trans (headParts y).1)
  have ds : (fun i : Fin 8 => Opening.digit x 8 i.val) =
      (fun i : Fin 8 => Opening.digit y 8 i.val) := Opening.vectorInjective ids
  have go : ∀ n ≤ 8, readBE (Opening.digit x 8) n =
      readBE (Opening.digit y 8) n := by
    intro n size
    induction n with
    | zero => rfl
    | succ n ih =>
      have same : Opening.digit x 8 n = Opening.digit y 8 n := congrFun ds ⟨n,size⟩
      rw [readBE,readBE,ih (by omega),same]
  have res := go 8 (by decide)
  rwa [Opening.wordRoundTrip x 8 a,Opening.wordRoundTrip y 8 b] at res

def frame (c : Nat) (items : Parts) : FrameData := ⟨head c,items⟩

def validItems (p : Path) (xs : Parts) :=
  0 < xs.length ∧ xs.length < 2^32 ∧
    xs.map List.length = List.replicate xs.length (width p)

variable {p : Path} {xs ys : Parts} {x y : Nat}

theorem decodeNode (h : validItems p xs) (c : Nat) :
    parse p (serialize (frame c xs)) = some (frame c xs) :=
  roundTrip ⟨headerLen _,h⟩

theorem allItems (a : validItems p xs) (b : validItems p ys) (c : x < 2^64) (d : y < 2^64)
    (eq : serialize (frame x xs) = serialize (frame y ys)) : x = y ∧ xs = ys := by
  have same := uniqueFrame (p := p) (d := frame x xs) (e := frame y ys) ⟨headerLen _,a⟩ ⟨headerLen _,b⟩ eq
  exact ⟨chainExact c d (congrArg FrameData.header same),congrArg FrameData.items same⟩

theorem itemAt (ok : validItems p xs) (chain i : Nat) :
    (parse p (serialize (frame chain xs))).bind (fun d => d.items[i]?) = xs[i]? := by
  rw [decodeNode ok]
  rfl

theorem noSwap (a : validItems p xs) (b : validItems p ys) (c : x < 2^64)
    (changed : xs ≠ ys) : serialize (frame x xs) ≠ serialize (frame x ys) :=
  fun eq => changed (allItems a b c c eq).2

end Ghost.RootWire

#print axioms Ghost.RootWire.headerLen
#print axioms Ghost.RootWire.headParts
#print axioms Ghost.RootWire.chainExact
#print axioms Ghost.RootWire.decodeNode
#print axioms Ghost.RootWire.allItems
#print axioms Ghost.RootWire.itemAt
#print axioms Ghost.RootWire.noSwap

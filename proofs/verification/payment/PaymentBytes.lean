import ApprovedInput
import ProofRoute
import PublicBlock

namespace Ghost.PaymentBridge

-- Interpret the registry equality tokens as fixed-width unsigned fields.
-- The width bounds are required for injectivity, not for serialization.
def word (n x : Nat) := List.ofFn (fun i : Fin n => Opening.digit x n i.val)

theorem length (n x : Nat) : (word n x).length = n := by simp [word]

theorem bytes (n x : Nat) : Signed.bounded (word n x) := by
  intro v mem
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
  exact Nat.mod_lt _ (by decide : 0 < 256)

theorem exactWord {n x y : Nat} (a : x < 256^n) (b : y < 256^n)
    (same : word n x = word n y) : x = y := by
  have eq : (fun i : Fin n => Opening.digit x n i.val) =
      (fun i : Fin n => Opening.digit y n i.val) := Opening.vectorInjective same
  exact (Opening.wordRoundTrip x n a).symm.trans
    ((Opening.readEqual n (fun i h => congrFun eq ⟨i,h⟩)).trans (Opening.wordRoundTrip y n b))

def sized (v : Registry.Binding) :=
  v.account < 256^20 ∧ v.key < 256^32 ∧ v.message < 256^32

def encode (v : Registry.Binding) : Signed.Content :=
  ⟨word 20 v.account,word 32 v.key,word 32 v.message⟩

theorem shape (v : Registry.Binding) : Signed.WellFormed (encode v) :=
  ⟨length _ _,length _ _,length _ _,bytes _ _,bytes _ _,bytes _ _⟩

def row (v : Registry.Binding) := Signed.content (encode v)

theorem rowWidth (v : Registry.Binding) : (row v).length = RootWire.width .payment :=
  RootWire.payBytes (length _ _) (length _ _) (length _ _)

theorem exactFields {a b} (ha : sized a) (hb : sized b) (eq : row a = row b) : a = b := by
  obtain ⟨p,k,m⟩ := RootWire.payFields (length 20 a.account) (length 20 b.account)
    (length 32 a.key) (length 32 b.key) (x := word 32 a.message) (y := word 32 b.message) eq
  have addr := exactWord ha.1 hb.1 p
  have key := exactWord ha.2.1 hb.2.1 k
  have msg := exactWord ha.2.2 hb.2.2 m
  cases a; cases b
  simp only at addr key msg
  simp [addr,key,msg]

def canonical (xs : List Registry.Binding) := ∀ v ∈ xs, sized v

theorem exactList {xs ys} (a : canonical xs) (b : canonical ys)
    (eq : xs.map row = ys.map row) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using eq.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at eq
      have top := exactFields (a x (by simp)) (b y (by simp)) eq.1
      simp only [List.cons.injEq]
      exact ⟨top, ih (fun v hv => a v (by simp [hv]))
        (fun v hv => b v (by simp [hv])) eq.2⟩

end Ghost.PaymentBridge

#print axioms Ghost.PaymentBridge.length
#print axioms Ghost.PaymentBridge.bytes
#print axioms Ghost.PaymentBridge.exactWord
#print axioms Ghost.PaymentBridge.shape
#print axioms Ghost.PaymentBridge.rowWidth
#print axioms Ghost.PaymentBridge.exactFields
#print axioms Ghost.PaymentBridge.exactList

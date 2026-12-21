import NetworkOrder
import Content

namespace Ghost.Recovery
open Opening

abbrev Bytes := List Nat
def label := "ghost/content-fingerprint/v1".toList.map Char.toNat
def fileInput (f : Bytes) := (label.length :: label) ++ (RootWire.idBytes f.length ++ f)

def associated (chain : Nat) :=
  "ghost/data-copy/v1".toList.map Char.toNat ++ (RootWire.idBytes chain ++ [0,1,2,2])

def copyBytes (n : Nat) := n + 24 + 16
def readable (capacity n total : Nat) :=
  n / 64 < 2^32-1 ∧ copyBytes n ≤ capacity ∧ total = copyBytes n

theorem sizes : label.length = 28 ∧ (associated 0).length = 30 := by decide

theorem separateChains {x y : Nat} (a : x < 2^64) (b : y < 2^64)
    (eq : associated x = associated y) : x = y := by
  have ids : RootWire.idBytes x = RootWire.idBytes y :=
    List.append_cancel_right (List.append_cancel_left eq)
  exact RootWire.chainExact a b (congrArg (· ++ [0,2,2]) ids)

theorem actualBytes (f : Bytes) : (fileInput f).drop 37 = f := by
  have n : (label.length :: label).length = 29 := by decide
  have slot : (RootWire.idBytes f.length).length = 8 := by simp [RootWire.idBytes]
  rw [fileInput,←List.append_assoc]
  exact List.drop_left' (by rw [List.length_append,n,slot])

theorem injective {a b : Bytes} (eq : fileInput a = fileInput b) : a = b :=
  (actualBytes _).symm.trans ((congrArg (List.drop 37) eq).trans (actualBytes _))

theorem sizeLimit {cap n z} (ok : readable cap n z) :
    n < 274877906880 ∧ 40 ≤ z ∧ n ≤ z ∧ z ≤ cap ∧ z-40 = n := by
  unfold readable copyBytes at ok
  omega

def split (n : Nat) (s : Bytes) := (s.take 24,(s.drop 24).take n,s.drop (24+n))

theorem partition {cap n s} (ok : readable cap n (List.length s)) :
    let (nonce,body,tag) := split n s
    nonce.length = 24 ∧ body.length = n ∧ tag.length = 16 ∧ nonce ++ body ++ tag = s := by
  unfold readable copyBytes at ok
  simp only [split,List.length_take,List.length_drop]
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [List.append_assoc,← List.drop_drop,List.take_append_drop,List.take_append_drop]

structure Record where
  network : Nat
  size : Nat
  fingerprint : Digest

def matchesFile (K : Opening.Hash) (r : Record) (f : Bytes) :=
  r.size = f.length ∧ r.fingerprint = K (fileInput f)

-- A successful decryption is a premise. Key recovery, capacity,
-- successful allocation and authentication remain external conditions.
structure Copy where
  wire : Bytes
  network : Nat
  plain : Bytes
  authentic : Bool

def reads (cap : Nat) (r : Record) (c : Copy) :=
  readable cap r.size c.wire.length ∧ associated r.network = associated c.network ∧
  c.authentic = true ∧ c.plain.length = r.size

def funded (K : Opening.Hash) (cap : Nat) (r : Record) (f : Bytes) (backup : Option Copy) :=
  matchesFile K r f ∧ ∀ c, backup = some c → reads cap r c ∧ c.plain = f

def opens (K : Opening.Hash) (cap : Nat) (r : Record) (c : Copy) :=
  reads cap r c ∧ matchesFile K r c.plain

variable {cap : Nat} {K : Opening.Hash} {r : Record} {f : Bytes} {c : Copy}

theorem saved (h : funded K cap r f (some c)) : opens K cap r c ∧ c.plain = f := by
  obtain ⟨ok,eq⟩ := h.2 c rfl
  exact ⟨⟨ok,eq.symm ▸ h.1⟩,eq⟩

theorem recover {old : Option Copy} (h : funded K cap r f old) (success : opens K cap r c)
    (bind : Agrees K (fileInput f) (fileInput c.plain)) : c.plain = f :=
  (injective (bind (h.1.2.symm.trans success.2.2))).symm

theorem contentIdentity (h : opens K cap r c) (net : r.network < 2^64) (source : c.network < 2^64) :
    c.network = r.network ∧ c.authentic = true ∧ c.wire.length = c.plain.length + 40 ∧
    r.fingerprint = K (fileInput c.plain) := by
  obtain ⟨⟨shape,eq,ok,len⟩,_,hash⟩ := h
  refine ⟨(separateChains net source eq).symm,ok,?_,hash⟩
  rw [shape.2.2,len]
  unfold copyBytes
  omega

end Ghost.Recovery

#print axioms Ghost.Recovery.sizes
#print axioms Ghost.Recovery.separateChains
#print axioms Ghost.Recovery.actualBytes
#print axioms Ghost.Recovery.injective
#print axioms Ghost.Recovery.sizeLimit
#print axioms Ghost.Recovery.partition
#print axioms Ghost.Recovery.saved
#print axioms Ghost.Recovery.recover
#print axioms Ghost.Recovery.contentIdentity

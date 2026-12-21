import Retained

/- A packed, finite view of synthetic accepted examples. The Rust
   generator checks every row before packing. Only cells observed by
   the following theorems are represented here. -/
namespace Ghost.Opening

structure Sample where
  network : Nat
  header : Nat
  trailer : Nat
  values : Nat
  blocks : Nat
  digests : Nat
  directions : Nat
  carried : Nat
  message : Nat
  result : Nat

-- Raw bytes from an authenticated single-receipt block, the bloom and
-- topic used by the source check, and the input and output at its root.
structure ReceiptBytes where
  raw : Nat
  bloom : Nat
  topic : Nat
  input : Nat
  root : Nat

-- Public fields from the transaction and the authenticated deposit
-- log in the fixed signed fixture. The proof treats the header as given.
structure DepositBytes where
  payload : Nat
  amountWord : Nat
  emitter : Nat
  topic : Nat
  logData : Nat
  root : Nat
  entry : Nat

namespace Sample

def byteAt (n i : Nat) : Fin 256 :=
  ⟨(n >>> (8*i)) % 256, Nat.mod_lt _ (by decide)⟩

def packed (n : Nat) (i : Fin 32) : Fin 256 := byteAt n i.val

def packet (s : Sample) (p : Plan) : Packet where
  network := fun i => byteAt s.network i.val
  envelope := fun i =>
    if i < nodeProof then byteAt s.header i else
    if nodeNote ≤ i then byteAt s.trailer (i - nodeNote) else 0
  context := fun _ => 0
  binding := packed (s.values >>> (8*(p.publicSize - 32)))

def block (s : Sample) (r : Nat) := s.blocks >>> (8*blockBytes*(r/rounds))
def output (s : Sample) (r : Nat) := s.digests >>> (256*(r/rounds))

def limb (n i : Nat) := (n >>> (16*i)) % 65536

def trace (s : Sample) (r c : Nat) : Nat :=
  if carryBase ≤ c then limb s.carried (c - carryBase) else
  if c = directionColumn then (s.directions >>> (r/rounds)) % 2 else
  if blockBase ≤ c then (s.block r >>> (c - blockBase)) % 2 else
  if r % rounds = rounds - 1 then
    if 2629 ≤ c ∧ c < 2633 then limb (s.output r) (c - 2629)
    else if 2469 ≤ c ∧ c < 2481 then limb (s.output r) (4 + c - 2469) else 0
  else 0

theorem canonical (s : Sample) (r c : Nat) : s.trace r c < modulus := by
  unfold trace limb modulus
  repeat' first | omega | split

theorem stable (s : Sample) (r c : Nat) (h : carryBase ≤ c) :
    s.trace (r+1) c = s.trace r c := by simp only [trace, if_pos h]

def event (s : Sample) (act : Spend.Action) : Use :=
  let p := match act with
    | .coin => coin
    | .release | .revoke => data
  ⟨act, s.packet p, s.trace⟩

def tagged (s : Sample) : List Nat :=
  List.ofFn (fun i : Fin 101 => (byteAt s.message i.val).val)

def Matches (s : Sample) (K : Hash) : Prop :=
  K s.tagged = packed s.result

def Public (s : Sample) (p : Plan) (route : Nat → Source) : Prop :=
  ∀ i : Fin p.publicSize, (s.packet p).publicAt route i.val = (byteAt s.values i.val).val

theorem publishedBytes (s : Sample) (p : Plan) (route : Nat → Source)
    (h : s.Public p route) (i : Nat) (hi : i < p.publicSize) :
    (s.packet p).publicAt route i < 256 :=
  (h ⟨i,hi⟩).symm ▸ (byteAt s.values i).isLt

theorem constrains (s : Sample) (p : Plan) (route : Nat → Source)
    {K : Hash} (known : s.Matches K) (pub : s.Public p route)
    (size : 111 ≤ p.publicSize) (dest : p.markerOutput = some 79)
    (input : ∀ i : Fin 80, key (fingerprint p (s.trace)) i =
      s.trace (firstRow p.fingerprintRow (p.fingerprintStart + (32 + i.val))) (carryBase + i.val) % modulus)
    (marker : ∀ i : Fin 80, markerBytes p (s.trace) i =
      s.trace (firstRow p.markerRow (p.markerStart + i.val)) (carryBase + i.val) % modulus)
    (msg : p.markerTag ++ List.ofFn (markerBytes p (s.trace)) = s.tagged)
    (evaluation : ∀ j, digestRow p (s.trace) j = pairLE (digestNat (packed s.result)) j)
    (output : ∀ j, pairLE (published ((s.packet p).publicAt route) 79) j % modulus =
      digestRow p (s.trace) j) :
    PublishedMarker K p (s.trace) ((s.packet p).publicAt route) 79 := by
  refine ⟨⟨?_, input, marker⟩, ?_, dest, ?_, output⟩
  · intro r _ i
    rw [stable s r _ (by omega)]
  · intro j
    rw [msg, show K s.tagged = _ from known]
    exact evaluation j
  · intro i hi
    exact s.publishedBytes p route pub (79+i) (by omega)

theorem finite {n : Nat} {P : Nat → Prop} (test : ∀ j : Fin n, P j.val) :
    ∀ j < n, P j := fun j bound => test ⟨j,bound⟩

end Sample

end Ghost.Opening
#print axioms Ghost.Opening.Sample.canonical
#print axioms Ghost.Opening.Sample.stable
#print axioms Ghost.Opening.Sample.constrains

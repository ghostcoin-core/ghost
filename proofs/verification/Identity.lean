import Membership

/- From a retained opening to a particular funded leaf. Distinguish the
   same input, equal commitment bytes and authenticated position. -/
namespace Ghost.Opening

theorem vectorInjective {n : Nat} {a b : Bytes n} (same : List.ofFn a = List.ofFn b) :
    a = b := by
  funext i
  have eq := congrArg (fun xs : List Nat => xs[i.val]?) same
  simpa only [List.getElem?_ofFn, dif_pos i.isLt, Option.some.injEq] using eq

theorem wordRoundTrip (v n : Nat) (bound : v < 256^n) :
    readBE (digit v n) n = v := by
  induction n generalizing v with
  | zero =>
    rw [Nat.pow_zero] at bound
    rw [readBE]; omega
  | succ n ih =>
    have shifted : v / 256 < 256^n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      rw [Nat.pow_succ] at bound
      exact bound
    have same : readBE (digit v (n+1)) n = readBE (digit (v/256) n) n := by
      apply readEqual
      intro i hi
      unfold digit
      rw [show n+1-1-i = n-1-i+1 by omega, Nat.pow_succ', Nat.div_div_eq_div_mul]
    rw [readBE, same, ih _ shifted]
    simp only [digit, Nat.add_sub_cancel, Nat.sub_self, Nat.pow_zero, Nat.div_one]
    omega

theorem sameAmount {v w} (left : v < 256^32) (right : w < 256^32)
    (same : encoded v = encoded w) : v = w := by
  have eq : (fun i : Fin 32 => digit v 32 i.val) = (fun i => digit w 32 i.val) :=
    vectorInjective same
  exact (wordRoundTrip v 32 left).symm.trans
    ((readEqual 32 (fun i h => congrFun eq ⟨i,h⟩)).trans (wordRoundTrip w 32 right))

def Input.fp (a : Input) := (plan a.kind).fingerprintTag ++ List.ofFn a.body
def Input.message (K : Hash) (a : Input) :=
  match a.kind with
  | .coinV2 => nodeCoinTag ++ nodeCoinKind ++ digestList (K a.fp) ++ encoded a.value
  | .dataV2 => nodeDataTag ++ nodeDataKind ++ encoded nodeReserve ++ digestList (K a.fp)

theorem commitmentMessage (K a) : Input.commitment K a = K (Input.message K a) := by
  obtain ⟨n,k,f,v⟩ := a
  cases k <;> rfl

def Input.canonical (a : Input) :=
  match a.kind with
  | .coinV2 => a.value < 256^32
  | .dataV2 => a.value = nodeReserve

theorem canonicalInput {K u} (h : Verified K u) : u.input.canonical := by
  obtain ⟨act,x,t⟩ := u
  cases act with
  | coin =>
    have hlt := (coinValue (show CoinVerified K x t from h)).1
    exact Nat.lt_trans hlt (by decide)
  | release | revoke => rfl

theorem canonicalChange {K u} (h : OutputRows K u) : u.successor.canonical := by
  exact Nat.lt_trans (coinValue h.proof).2.2.1 (by decide)

-- Assumptions apply solely to the two actual pairs of messages.
def OpeningBinding (K : Hash) (a b : Input) :=
  Agrees K (a.message K) (b.message K) ∧ Agrees K a.fp b.fp

theorem sameOpening {K a b} (na : a.canonical) (nb : b.canonical)
    (network : a.network = b.network) (kind : a.kind = b.kind)
    (binding : OpeningBinding K a b) (leaf : a.commitment K = b.commitment K) : a = b := by
  rw [commitmentMessage, commitmentMessage] at leaf
  have messages := binding.1 leaf
  have contents : K a.fp = K b.fp ∧ a.value = b.value := by
    unfold Input.message at messages
    unfold Input.canonical at na nb
    rw [←kind] at messages nb
    cases k : a.kind with
    | coinV2 =>
      rw [k] at messages na nb
      have split := List.append_inj messages (by simp only [List.length_append, digestList, vector, List.length_ofFn])
      exact ⟨digestEq (List.append_cancel_left split.1), sameAmount na nb split.2⟩
    | dataV2 =>
      rw [k] at messages na nb
      exact ⟨digestEq (List.append_cancel_left messages), Eq.trans na (Eq.symm nb)⟩
  have frames := binding.2 contents.1
  unfold Input.fp at frames
  rw [kind] at frames
  have body := vectorInjective (List.append_cancel_left frames)
  obtain ⟨an,ak,af,av⟩ := a
  obtain ⟨bn,bk,bf,bv⟩ := b
  have value := contents.2
  simp only at network kind body value
  simp [network, kind, body, value]

def Matches (K : Hash) (a b : Input) :=
  a.network = b.network ∧ a.kind = b.kind ∧ a.commitment K = b.commitment K

open Classical in
noncomputable def chargedTo (K : Hash) (a : Input) (wins : List Use) :=
  wins.filter (fun u => decide (Matches K u.input a))

theorem fundedUses {K s es a} (canon : a.canonical) (ok : Sound K es)
    (binding : ∀ u ∈ (replay s es).2, Matches K u.input a → OpeningBinding K u.input a) :
    chargedTo K a (replay s es).2 = uses a (replay s es).2 := by
  unfold chargedTo uses
  apply List.filter_congr
  intro u hu
  have iff : Matches K u.input a ↔ u.input = a := by
    constructor
    · intro h
      exact sameOpening (canonicalInput (verifiedWin ok hu)) canon h.1 h.2.1
        (binding u hu h) h.2.2
    · intro h
      rw [h]; exact ⟨rfl,rfl,rfl⟩
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using iff)

theorem onePerCommitment {K s es a} (canon : a.canonical) (ok : Sound K es)
    (stable : Stable (a.slot K) s es)
    (binding : ∀ u ∈ (replay s es).2, Matches K u.input a → OpeningBinding K u.input a) :
    Spend.used s (a.slot K) + (chargedTo K a (replay s es).2).length ≤ 1 := by
  rw [fundedUses canon ok binding]
  exact onePerOpening a ok stable

end Ghost.Opening
#print axioms Ghost.Opening.wordRoundTrip
#print axioms Ghost.Opening.sameAmount
#print axioms Ghost.Opening.canonicalInput
#print axioms Ghost.Opening.canonicalChange
#print axioms Ghost.Opening.sameOpening
#print axioms Ghost.Opening.fundedUses
#print axioms Ghost.Opening.onePerCommitment

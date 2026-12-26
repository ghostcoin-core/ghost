import FeeAdapter
import PayPacket

namespace Ghost.AdmissionFees
open CoinAdmission

def coinAt (p : Profile) (s : Snapshot) : Snapshot :=
  {s with now := atPrice p s.now, price := (quote .coin p none).result}

-- All non-price requirements on a payment at construction, parameterized
-- by a numeric price. No supplied result controls fee admission.
def CoinPolicy (s : Snapshot) (t : Terms) (fee : Nat) :=
  Current s t ∧ s.opening = some (s.coin.leaf,s.coin.marker) ∧ s.coin.marker ≠ 0 ∧
  s.path ≠ none ∧ fee ≤ t.limit ∧ fee < s.coin.amount ∧ t.recipient ≠ 0 ∧
  (∀ n, t.partialAmount = some n → 0 < n ∧ n < s.coin.amount - fee) ∧
  s.coin.number + 1 < 2^64

variable {p q : Profile} {s u : Snapshot} {t : Terms} {r : Reply} {x : RevealEncoding.Coin}

theorem coinPrice (ok : (run (approval (coinAt p s) t)).error = none) :
    quote .coin p none = .fee (coinAt p s).fee := by
  have good := ((approvalIff ..).mp ok).1.2.2.2.1
  exact (fresh ..).mpr ((toPrice ..).mp good)

theorem coinLaunch (p : Profile) (s : Snapshot) (t : Terms) :
    (run (approval (coinAt p s) t)).error = none ↔
      Live p .coin (p.current .coin) ∧ CoinPolicy s t (p.current .coin) := by
  constructor
  · intro ok
    have price := (fresh ..).mp (coinPrice ok)
    rw [price.1]
    obtain ⟨⟨a,b,c,_,d⟩,rest⟩ := (approvalIff ..).mp ok
    exact ⟨price.2,a,b,c,d,rest⟩
  · rintro ⟨live,a,b,c,d,rest⟩
    have made : (coinAt p s).price = .ok (p.current .coin) := (toPrice ..).mpr ⟨rfl,live⟩
    have fee : (coinAt p s).fee = p.current .coin := by simp [Snapshot.fee,made]
    apply (approvalIff ..).mpr
    refine ⟨⟨a,b,c,by rw [fee,made],d⟩,?_⟩
    unfold Within
    rw [fee]
    exact rest

theorem quotedCoin (ok : (run (approval (coinAt p s) t)).error = none) :
    Quoted (coinAt p s) (coinAt q u) ↔ Repriced p q .coin := by
  have made := coinPrice ok
  have small := (maximumWord ((fresh ..).mp made).2).2.2.1
  have fits : (coinAt p s).fee < 256^16 := by omega
  rw [← repriceIff made, ← readPacked fits]
  exact numericCheck q .coin _ (packedSize ..)

theorem coinSubmission (ok : (run (approval (coinAt p s) t)).error = none)
    (a : Checked s) (b : Checked u) (id : t.chain < 256^8)
    (wf : WellFormed r) (seen : x = handoff (coinAt p s) (coinAt q u) t r)
    (digest : Bytes → Bytes) (proof bytes : Bytes) (ticket : RevealEncoding.Pending) :
    x.tracked digest proof = .ok (bytes,ticket) ↔ Matching s u t ∧
      RootAccepted (coinAt p s) (coinAt q u) ∧ Repriced p q .coin ∧
      proof.length ≤ 1638400 ∧ bytes = x.packet proof ∧ ticket.network = u.now.tip.network ∧
      ticket.hash = digest bytes := by
  rw [submissionIff (made := coinAt p s) (fresh := coinAt q u) a b id wf seen,quotedCoin ok]
  rfl

-- Combine both public decisions with the observed prover result. A
-- replacement can preserve the price while invalidating another gate.
theorem coinLifecycle (a : Checked s) (b : Checked u) (id : t.chain < 256^8)
    (wf : WellFormed r) (seen : x = handoff (coinAt p s) (coinAt q u) t r)
    (digest : Bytes → Bytes) (proof bytes : Bytes) (ticket : RevealEncoding.Pending) :
    ((run (approval (coinAt p s) t)).error = none ∧ post r = none ∧
      x.tracked digest proof = .ok (bytes,ticket)) ↔
    (Live p .coin (p.current .coin) ∧ CoinPolicy s t (p.current .coin)) ∧
    (r.success = true ∧ r.tag ≠ List.replicate 16 0 ∧ r.nextMarker ≠ List.replicate 32 0) ∧
    Matching s u t ∧ RootAccepted (coinAt p s) (coinAt q u) ∧ Repriced p q .coin ∧
    proof.length ≤ 1638400 ∧ bytes = x.packet proof ∧ ticket.network = u.now.tip.network ∧
    ticket.hash = digest bytes := by
  rw [← coinLaunch,← postIff]
  exact and_congr_right fun ok => and_congr_right fun _ => coinSubmission ok a b id wf seen _ _ _ _

-- Read the packet back on the new branch. Its fee is exactly the old
-- header-derived quote. It still covers the new child and consumes part
-- of the original amount along with the payout and change.
theorem rawCoin {old now : Tail}
    (ok : (run (approval (coinAt (profile old) s) t)).error = none)
    (a : Checked s) (b : Checked u) (id : t.chain < 256^8) (wf : WellFormed r)
    (seen : x = handoff (coinAt (profile old) s) (coinAt (profile now) u) t r)
    (bound : s.coin.amount ≤ limit) (recipient : t.recipient < 256^20)
    {digest : Bytes → Bytes} {proof bytes : Bytes} {ticket : RevealEncoding.Pending}
    (sent : x.tracked digest proof = .ok (bytes,ticket)) :
    let payment := value ((bytes.drop 127).take 32)
    let price := value ((bytes.drop 159).take 32)
    Repriced (profile old) (profile now) .coin ∧ price = (profile old).current .coin ∧
    Accounted (profile now) .coin price ∧ Quote.units .coin * (profile now).beta ≤ price ∧ price ≤ t.limit ∧
    0 < payment ∧ payment + (CoinAdmission.request (coinAt (profile old) s) t).change + price = s.coin.amount ∧
    ((CoinAdmission.request (coinAt (profile old) s) t).change = 0 ↔ t.partialAmount = none) := by
  have live := ((coinSubmission ok a b id wf seen _ _ _ _).mp sent).2.2.1
  obtain ⟨_,_,_,price,budget,positive,maxFee,all⟩ :=
    packetBudget wf seen bound recipient ok sent
  have made := coinPrice ok
  have later := (repriceIff made).mpr live
  exact ⟨live,price.trans ((fresh ..).mp made).1.symm,price.symm ▸ accounted later,
    price.symm ▸ (maximumWord later).2.2.2,maxFee,positive,budget,all⟩

#print axioms coinPrice
#print axioms coinLaunch
#print axioms quotedCoin
#print axioms coinSubmission
#print axioms coinLifecycle
#print axioms rawCoin

end Ghost.AdmissionFees

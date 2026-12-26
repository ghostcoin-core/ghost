import ValueWrites

namespace Ghost.ValueFlow

open Ghost.Opening
open Ghost.Journal (Frame)
open Ghost.TotalWords (words)

def fundsView (m : Money) (held : Nat) : View :=
  ⟨m.accounts, ⟨m.incoming,m.outgoing,held⟩⟩

def payment (o : Terms) (u : Use) : List Op :=
  .post (.release (words u.debit)) ::
    ((match u.kind with
    | .coinV2 => [.add (destination u) u.packet.out]
    | .dataV2 => []) ++ [.add o.miner (tip u o.reference o.base)])

def ordinary (o : Terms) : Request → List Op
  | .deposit k _ => deposit true o.sender (o.locked k)
  | .spend u => payment o u

def retained (a : Operation) (f : Frame Notice) :=
  if (a.call.execute f).2 then ordinary a.terms a.call.request else []

def batch (f : Frame Notice) : List Operation → List Op
  | [] => []
  | a :: rest => retained a f ++ batch (a.call.execute f).1 rest

variable {K : Hash} {m : Money} {xs : List Holder} {o : Terms} {r : Nat}

theorem reservePosting {k : Kind} (valid : Backed m xs r) (can : CanLock m xs o k)
    (d : Digest) (held : Nat) :
    inspect (fundsView m held) (ordinary o (.deposit k d)) =
      some (fundsView (m.locked o k) held) := by
  have bound := amountWithin valid.uniq can.owner m.accounts
  have cap := valid.small
  simp only [Money.book,Book.stock] at cap
  have fit : m.accounts o.sender < 2^256 := by omega
  exact funded true can.funded fit can.room

theorem revealPosting {u : Use} (valid : Backed m xs r) (can : CanPay m xs o u)
    (proof : Verified K u) (held : Nat) :
    inspect (fundsView m held) (payment o u) = some (fundsView (m.paid o u) held) := by
  obtain ⟨room,before,afterPay⟩ := settlementRange valid can proof
  unfold payment
  cases d : u.kind with
  | coinV2 =>
    exact sequence (outgoing _ room) (sequence (plus _ before) (plus _ afterPay))
  | dataV2 =>
    have zero := (dataReserveSettlement proof can.fees d).1
    simp only [fundsView,Money.paid,zero,plusZero] at afterPay ⊢
    exact sequence (outgoing _ room) (plus _ afterPay)

theorem onePosting {w f a} (check : Call.Checked K w (Operation.call a))
    (valid : Backed (funds f) xs r) (ready : a.ready f xs) (held : Nat) :
    inspect (fundsView (funds f) held) (retained a f) =
      some (fundsView (funds (a.call.execute f).1) held) := by
  unfold retained
  cases flag : (a.call.execute f).2 with
  | false =>
    rw [rejectedFunds flag]
    rfl
  | true =>
    rw [(oneLedger check valid ready flag).1,if_pos rfl]
    have can := (ready flag).2
    cases req : a.call.request with
    | deposit k d =>
      rw [req] at can
      exact reservePosting valid can d held
    | spend u =>
      rw [req] at can
      exact revealPosting valid can (admissionProof check flag req) held

theorem allPostings {w f ops} (checks : CallsChecked K w (ops.map Operation.call))
    (valid : Backed (funds f) xs r) (cov : Covered xs f ops) (held : Nat) :
    inspect (fundsView (funds f) held) (batch f ops) =
      some (fundsView (funds (lastFrame f ops)) held) := by
  induction ops generalizing f r with
  | nil => rfl
  | cons a rest ih =>
    have head := checks a.call List.mem_cons_self
    have tail : CallsChecked K w (rest.map Operation.call) :=
      fun c mem => checks c (List.mem_cons_of_mem a.call mem)
    exact sequence (onePosting head valid cov.1 held)
      (ih tail (oneStep head valid cov.1).2 cov.2)

theorem frameExecution {w f ops slots held}
    (safe : Supply.Safe xs (Supply.frameState f held slots r))
    (checks : CallsChecked K w (ops.map Operation.call)) (cov : Covered xs f ops) :
    inspect (view (Supply.frameState f held slots r)) (batch f ops) =
    some (view (Supply.frameState (lastFrame f ops) held slots (r + volume retiredBy f ops))) := by
  have limit := safe.bound
  have h := safe.backed
  simp only [Supply.frameState] at h
  simp only [Supply.stock,Supply.frameState,Escrow.value] at limit
  have valid : Backed (funds f) xs r := by
    refine ⟨safe.distinct, ⟨h.covered,h.fits.1⟩,?_⟩
    simp only [Money.book,Book.stock,Book.held]
    omega
  exact allPostings checks valid cov held

#print axioms reservePosting
#print axioms revealPosting
#print axioms onePosting
#print axioms allPostings
#print axioms frameExecution

end Ghost.ValueFlow

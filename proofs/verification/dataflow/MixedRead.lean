import MixedReceipts

namespace Ghost.DataFlow

open Ghost.Opening (Holder totalOf)
open Ghost.Emission (issued)
open Ghost.PrivateSettlement (positions)

structure Seen where
  height : Nat
  gas : Nat
  nonce : Nat
  incoming : Nat
  outgoing : Nat
  balances : List Nat
  coins : Nat
  files : Nat
  coinPositions : List Nat
  coinMarkers : List Nat
  fileMarkers : List Nat
  bills : List Receipt
  deriving DecidableEq, Repr

def read (xs : List Holder) (payer : Holder) (rs : List Block) (r : Block) (q u : Ledger) : Seen :=
  ⟨q.coin.bases.length,u.coin.parent.used,u.coin.nonces payer,
    u.coin.state.pool.incoming,u.coin.state.pool.outgoing,xs.map u.coin.state.accounts,
    u.coin.book.issued.length,u.files.issued.length,
    (positions 0 (coins (rs ++ [r]))).map Prod.snd,
    u.coin.book.markers.reverse,u.files.markers.reverse,receipts r 0 r.items⟩

def Seen.hidden (s : Seen) := s.incoming - s.outgoing
def Seen.stock (s : Seen) := s.balances.sum + s.hidden

structure Sound (s : Seen) : Prop where
  onePayment : (s.bills.map Receipt.charged).sum =
    (s.bills.map Receipt.paid).sum + (s.bills.map Receipt.burned).sum
  gas : (s.bills.map Receipt.gas).sum = s.gas
  noDeficit : s.outgoing ≤ s.incoming
  validIndex : ∀ pos ∈ s.coinPositions, pos < s.coins
  paired : s.coinMarkers.length = s.coinPositions.length
  uniqueCoin : s.coinMarkers.Nodup
  uniqueFile : s.fileMarkers.Nodup
  covered : s.fileMarkers.length ≤ s.files
  stock : s.stock ≤ issued .fast s.height

variable {xs : List Holder} {payer : Holder} {rs ts : List Block} {r : Block} {p : Quote.Parent}
  {q u : Ledger} {seen : List Seen} {s : Seen}

theorem readSupply (fit : p.base < 2^128) (keys : xs.Nodup)
    (before : run xs (initial p) rs = some q) (yes : step xs q r = some u) :
    (read xs payer rs r q u).hidden = assets u ∧
    (read xs payer rs r q u).stock + burning (rs ++ [r]) + forfeits (rs ++ [r]) =
      issued .fast (read xs payer rs r q u).height := by
  have path := recorded fit before
  have next := path.more yes
  have eq : (read xs payer rs r q u).hidden = assets u := by
    simp only [Seen.hidden,read,next.valid.funds,Nat.add_sub_cancel_left]
  refine ⟨eq,?_⟩
  rw [Seen.stock,eq]
  simpa only [read,path.length,List.length_append,List.length_singleton,totalOf]
    using next.stock keys

theorem readSound (fit : p.base < 2^128) (keys : xs.Nodup)
    (before : run xs (initial p) rs = some q) (yes : step xs q r = some u) :
    Sound (read xs payer rs r q u) := by
  have after : run xs (initial p) (rs ++ [r]) = some u := by
    rw [compose,before,Option.bind_some,run,yes,Option.bind_some,run]
  have valid := (recorded fit after).valid
  have payment := headerReceipt (recorded fit before).valid yes
  have order := storedOrder after
  have unique := orderedOnce fit after
  have value := (readSupply (payer := payer) fit keys before yes).2
  refine ⟨payment.2.2,payment.2.1,?_,?_,?_,?_,?_,?_,?_⟩
  · change u.coin.state.pool.outgoing ≤ u.coin.state.pool.incoming
    rw [valid.funds]
    exact Nat.le_add_right _ _
  · intro pos mem
    obtain ⟨k,h,rfl⟩ := List.mem_map.mp mem
    exact unique.2.2 k h
  · simp only [read,← order.1,List.length_map]
  · exact (List.reverse_perm _).nodup_iff.mpr valid.coins.unique
  · exact (List.reverse_perm _).nodup_iff.mpr valid.files.unique
  · simp only [read,List.length_reverse,NoteStock.sizes valid.files]
    exact Nat.le_add_left _ _
  · omega

def view (xs : List Holder) (payer : Holder) :
    List Block → Ledger → List Block → Option (List Seen)
  | _, _, [] => some []
  | rs,q,r :: ts => do
    let u ← step xs q r
    let tail ← view xs payer (rs ++ [r]) u ts
    return read xs payer rs r q u :: tail

theorem readAll (fit : p.base < 2^128) (keys : xs.Nodup)
    (before : run xs (initial p) rs = some q) (yes : view xs payer rs q ts = some seen) :
    (∃ u, run xs q ts = some u) ∧ seen.length = ts.length ∧ ∀ entry ∈ seen, Sound entry := by
  induction ts generalizing rs q seen with
  | nil => cases yes; exact ⟨⟨q,rfl⟩,rfl,by simp⟩
  | cons r ts ih =>
    rw [view] at yes
    cases h : step xs q r with
    | none => simp [h] at yes
    | some v =>
      cases e : view xs payer (rs ++ [r]) v ts with
      | none => simp [h,e] at yes
      | some tail =>
        simp [h,e] at yes
        cases yes
        have appended : run xs (initial p) (rs ++ [r]) = some v := by
          rw [compose,before,Option.bind_some,run,h,Option.bind_some,run]
        obtain ⟨⟨u,exec⟩,length,sound⟩ := ih appended e
        exact ⟨⟨u,by rw [run,h,Option.bind_some,exec]⟩,congrArg Nat.succ length,
          List.forall_mem_cons.mpr ⟨readSound fit keys before h,sound⟩⟩

#print axioms readSupply
#print axioms readSound
#print axioms readAll

end Ghost.DataFlow

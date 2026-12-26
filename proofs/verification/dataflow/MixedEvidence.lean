import MixedChecks

namespace Ghost.DataFlow

open Ghost.Opening (Holder)
open Ghost.Emission (issued)

structure Agrees (xs : List Holder) (payer : Holder) (s : Seen) (u : Ledger) : Prop where
  accounts : s.balances = xs.map u.coin.state.accounts
  nonce : s.nonce = u.coin.nonces payer
  incoming : s.incoming = u.coin.state.pool.incoming
  outgoing : s.outgoing = u.coin.state.pool.outgoing
  coinMarkers : s.coinMarkers = u.coin.book.markers.reverse
  fileMarkers : s.fileMarkers = u.files.markers.reverse
  coins : s.coins = u.coin.book.issued.length
  files : s.files = u.files.issued.length

variable {xs : List Holder} {payer : Holder} {rs ts bs : List Block} {q u : Ledger}
  {seen : List Seen} {s : Seen} {parent : Quote.Parent}

theorem nilRead (yes : view xs payer rs q ts = some []) : ts = [] := by
  cases ts with
  | nil => rfl
  | cons r ts =>
    rw [view] at yes
    cases h : step xs q r with
    | none => simp [h] at yes
    | some v =>
      cases e : view xs payer (rs ++ [r]) v ts <;> simp [h,e] at yes

theorem ending (ok : view xs payer rs q ts = some seen) (last : seen.getLast? = some s) :
    ∃ u, run xs q ts = some u ∧ Agrees xs payer s u := by
  induction ts generalizing rs q seen with
  | nil => cases ok; contradiction
  | cons r ts ih =>
    rw [view] at ok
    cases h : step xs q r with
    | none => simp [h] at ok
    | some t =>
      cases obs : view xs payer (rs ++ [r]) t ts with
      | none => simp [h,obs] at ok
      | some tail =>
        simp [h,obs] at ok
        cases ok
        rw [run,h,Option.bind_some]
        cases tail with
        | nil =>
          simp at last
          subst s
          rw [nilRead obs]
          exact ⟨t,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
        | cons x rest => exact ih obs last

theorem firstBlocks (yes : view xs payer rs q (ts ++ bs) = some seen) :
    view xs payer rs q ts = some (seen.take ts.length) := by
  induction ts generalizing rs q seen with
  | nil => simp [view]
  | cons r ts ih =>
    rw [List.cons_append,view] at yes
    cases h : step xs q r with
    | none => simp [h] at yes
    | some u =>
      cases rest : view xs payer (rs ++ [r]) u (ts ++ bs) with
      | none => simp [h,rest] at yes
      | some tail =>
        simp [h,rest] at yes
        cases yes
        simp [view,h,ih rest]

def logBurn (seen : List Seen) := (seen.map fun s => (s.bills.map Receipt.burned).sum).sum

theorem allBurns (ok : view xs payer rs q ts = some seen) : logBurn seen = burning ts := by
  induction ts generalizing rs q seen with
  | nil => cases ok; rfl
  | cons r ts ih =>
    rw [view] at ok
    cases h : step xs q r with
    | none => simp [h] at ok
    | some t =>
      cases obs : view xs payer (rs ++ [r]) t ts with
      | none => simp [h,obs] at ok
      | some tail =>
        simp [h,obs] at ok
        cases ok
        change ((receipts r 0 r.items).map Receipt.burned).sum + logBurn tail =
          burned r r.items + burning ts
        rw [ih obs,(receiptTotals r 0 r.items).2.2.2.1]

theorem Agrees.hidden (ok : Agrees xs payer s u) (valid : Valid u) :
    s.hidden = assets u := by
  rw [Seen.hidden,ok.incoming,ok.outgoing,valid.funds,Nat.add_sub_cancel_left]

theorem posted (fit : parent.base < 2^128) (keys : xs.Nodup)
    (yes : view xs payer [] (initial parent) ts = some seen) (last : seen.getLast? = some s) :
    ∃ u m v, run xs (initial parent) ts = some u ∧ Agrees xs payer s u ∧
      ValueFlow.run ValueFlow.empty (posts 0 ts) = some m ∧
      TotalWords.hidden m.totals = some v ∧ TotalWords.value v = s.hidden ∧
      s.balances = xs.map (AccountJournal.balances m.accounts) ∧
      s.stock + logBurn seen + forfeits ts = issued .fast ts.length := by
  obtain ⟨u,done,read⟩ := ending yes last
  obtain ⟨m,v,exec,accounts,_,words,amount,_,stock,_⟩ := fromOrigin fit keys done
  have balances := read.accounts.trans (congrArg (List.map · xs) accounts.symm)
  have value := amount.trans (read.hidden (recorded fit done).valid).symm
  refine ⟨u,m,v,done,read,exec,words,value,balances,?_⟩
  rw [Seen.stock,balances,allBurns yes,← value]
  exact stock

namespace Sample

theorem switched : view keys Sample.payer [] (initial seed) winning = some switchRead :=
  firstBlocks (ts := winning) (bs := [r14,r15,r16,r17,r18,r19,r20]) replacementBranch

theorem priorSupply : s8.stock + logBurn oldRead + forfeits former = issued .fast 8 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,eq⟩ := posted feeBound distinct priorBranch (s := s8) rfl
  exact eq

theorem selectedSupply : s20.stock + logBurn chosenRead + forfeits selected = issued .fast 16 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,eq⟩ := posted feeBound distinct replacementBranch (s := s20) rfl
  exact eq

theorem noOutstanding : ∃ u, run keys (initial seed) selected = some u ∧
    NoteStock.balance u.coin.book.live = 0 ∧ u.files.live = [] := by
  obtain ⟨u,done,ok⟩ := ending replacementBranch (s := s20) rfl
  have path := recorded feeBound done
  refine ⟨u,done,(noHiddenRemainder path).mp ?_⟩
  have empty := (ok.hidden path.valid).symm.trans finalMoney.2.2.2.2
  simpa [empty] using path.backing

end Sample

#print axioms nilRead
#print axioms ending
#print axioms firstBlocks
#print axioms allBurns
#print axioms Agrees.hidden
#print axioms posted
#print axioms Sample.switched
#print axioms Sample.priorSupply
#print axioms Sample.selectedSupply
#print axioms Sample.noOutstanding

end Ghost.DataFlow

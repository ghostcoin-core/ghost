import MixedChain

namespace Ghost.DataFlow

open Ghost.Opening (Holder totalOf)
open Ghost.Emission (issued)
open Ghost.TotalWords (value)
open Ghost.ValueFlow (Machine empty)

variable {xs : List Holder} {rs ts : List Block} {q u : Ledger} {parent : Quote.Parent}
  {m : Machine}

theorem Trace.width (path : Trace xs rs q) (keys : xs.Nodup) :
    totalOf q.coin.state.accounts xs < 2^128 ∧ assets q < 2^128 ∧
      burning rs + forfeits rs < 2^128 := by
  have bound := Emission.issuanceWidth .fast (ValueFlow.chainHeight path.chain)
  have eq := path.stock keys
  omega

theorem Trace.replay (path : Trace xs rs q) (keys : xs.Nodup) :
    ∃ m, ValueFlow.run empty (posts 0 rs) = some m ∧
      AccountJournal.balances m.accounts = q.coin.state.accounts ∧
      TotalWords.book m.totals = q.coin.state.pool := by
  obtain ⟨m,ok,_⟩ := (ValueFlow.fromGenesis keys path.chain).2.2
  exact ⟨m,ok,ValueFlow.readback keys path.chain ok⟩

theorem Trace.readHidden (path : Trace xs rs q) (keys : xs.Nodup)
    (read : ValueFlow.run empty (posts 0 rs) = some m) :
    ∃ hidden, TotalWords.hidden m.totals = some hidden ∧
      value hidden = assets q ∧ value (TotalWords.held m.totals) = 0 := by
  obtain ⟨v,h,sum,held⟩ := ValueFlow.hiddenWords keys path.chain read
  rw [(ValueFlow.readback keys path.chain read).2,path.valid.funds] at sum
  rw [path.valid.slots] at held
  exact ⟨v,h,by omega,held⟩

theorem fromOrigin (fit : parent.base < 2^128) (keys : xs.Nodup)
    (ok : run xs (initial parent) rs = some q) :
    ∃ m hidden, ValueFlow.run empty (posts 0 rs) = some m ∧
      AccountJournal.balances m.accounts = q.coin.state.accounts ∧
      TotalWords.book m.totals = q.coin.state.pool ∧
      TotalWords.hidden m.totals = some hidden ∧ value hidden = assets q ∧
      value (TotalWords.held m.totals) = 0 ∧
      totalOf (AccountJournal.balances m.accounts) xs + value hidden + burning rs + forfeits rs =
        issued .fast rs.length ∧
      ∀ a, a ∉ xs → AccountJournal.balances m.accounts a = 0 := by
  have path := recorded fit ok
  obtain ⟨m,read,accounts,pool⟩ := path.replay keys
  obtain ⟨v,words,amount,held⟩ := path.readHidden keys read
  refine ⟨m,v,read,accounts,pool,words,amount,held,?_,
    fun _ out => ValueFlow.noOtherFunds keys path.chain read out⟩
  rw [accounts,amount]
  exact path.stock keys

theorem eachPrefix (fit : parent.base < 2^128) (keys : xs.Nodup)
    (ok : run xs (initial parent) (rs ++ ts) = some q) :
    ∃ v, run xs (initial parent) rs = some v ∧ Trace xs rs v ∧
      run xs v ts = some q ∧ Keeps v q ∧ paidOut rs ≤ paidIn rs ∧
      totalOf v.coin.state.accounts xs + assets v + burning rs + forfeits rs =
        issued .fast rs.length := by
  rw [compose] at ok
  cases h : run xs (initial parent) rs with
  | none => simp [h] at ok
  | some v =>
    rw [h,Option.bind_some] at ok
    have path := recorded fit h
    have bound := path.backing
    exact ⟨v,rfl,path,ok,(later path.valid ok).2.1,by omega,path.stock keys⟩

theorem equalHeight (keys : xs.Nodup) (left : Trace xs rs q) (right : Trace xs ts u)
    (heights : rs.length = ts.length) :
    totalOf q.coin.state.accounts xs + assets q + burning rs + forfeits rs =
      totalOf u.coin.state.accounts xs + assets u + burning ts + forfeits ts := by
  rw [left.stock keys,right.stock keys,heights]

theorem noHiddenRemainder (path : Trace xs rs q) :
    paidOut rs = paidIn rs ↔
      NoteStock.balance q.coin.book.live = 0 ∧ q.files.live = [] := by
  have eq := path.backing
  unfold assets reserveOf at eq
  have zero : q.files.live.length * Opening.nodeReserve = 0 ↔ q.files.live = [] := by
    rw [Nat.mul_eq_zero]
    simp [Opening.nodeReserve]
  rw [← zero]
  omega

#print axioms Trace.width
#print axioms Trace.replay
#print axioms Trace.readHidden
#print axioms fromOrigin
#print axioms eachPrefix
#print axioms equalHeight
#print axioms noHiddenRemainder

end Ghost.DataFlow

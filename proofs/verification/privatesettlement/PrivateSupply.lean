import PrivateTrace

namespace Ghost.PrivateSettlement

open Ghost.Opening (Holder totalOf)
open Ghost.NoteStock (balance)
open Ghost.Emission (issued)
open Ghost.ValueFlow (Machine run empty)
open Ghost.TotalWords (value)

variable {xs : List Holder} {rs ts : List Row} {q u : Snapshot} {m : Machine}

theorem Trace.stock (path : Trace xs rs q) (keys : xs.Nodup) :
    totalOf q.state.accounts xs + balance q.book.live + burns rs = issued .fast rs.length := by
  obtain ⟨safe,stock,_⟩ := ValueFlow.fromGenesis keys path.chain
  have eq := (Supply.spendable safe).trans stock
  rw [path.slots,path.retired,path.funds,Nat.add_sub_cancel_left] at eq
  exact eq

theorem Trace.bounds (path : Trace xs rs q) (keys : xs.Nodup) :
    totalOf q.state.accounts xs < 2^128 ∧ balance q.book.live < 2^128 ∧
    burns rs < 2^128 := by
  have bound := Emission.issuanceWidth .fast (ValueFlow.chainHeight path.chain)
  have eq := path.stock keys
  omega

theorem Trace.replay (path : Trace xs rs q) (keys : xs.Nodup) :
    ∃ m, run empty (programAt 0 rs) = some m ∧
      AccountJournal.balances m.accounts = q.state.accounts ∧
      TotalWords.book m.totals = q.state.pool := by
  obtain ⟨m,ok,_⟩ := (ValueFlow.fromGenesis keys path.chain).2.2
  exact ⟨m,ok,ValueFlow.readback keys path.chain ok⟩

theorem Trace.wordBalance (path : Trace xs rs q) (keys : xs.Nodup)
    (done : run empty (programAt 0 rs) = some m) :
    ∃ hidden, TotalWords.hidden m.totals = some hidden ∧
      value hidden = balance q.book.live ∧ value (TotalWords.held m.totals) = 0 := by
  obtain ⟨v,h,sum,held⟩ := ValueFlow.hiddenWords keys path.chain done
  rw [(ValueFlow.readback keys path.chain done).2,path.funds] at sum
  rw [path.slots] at held
  exact ⟨v,h,by omega,held⟩

theorem Trace.storedSupply (path : Trace xs rs q) (keys : xs.Nodup)
    (done : run empty (programAt 0 rs) = some m) :
    totalOf (AccountJournal.balances m.accounts) xs + balance q.book.live + burns rs =
      issued .fast rs.length ∧
    ∀ a, a ∉ xs → AccountJournal.balances m.accounts a = 0 := by
  constructor
  · rw [(ValueFlow.readback keys path.chain done).1]
    exact path.stock keys
  · exact fun _ outside => ValueFlow.noOtherFunds keys path.chain done outside

theorem equalHeight (keys : xs.Nodup) (l : Trace xs rs q) (r : Trace xs ts u)
    (length : rs.length = ts.length) :
    totalOf q.state.accounts xs + balance q.book.live + burns rs =
      totalOf u.state.accounts xs + balance u.book.live + burns ts := by
  rw [l.stock keys,r.stock keys,length]

theorem noUnfundedPayout (path : Trace xs (rs ++ ts) q) :
    ((events rs).map NoteStock.Change.cost).sum ≤ ((events rs).map NoteStock.Change.gain).sum := by
  have all := path.notes
  rw [show events (rs ++ ts) = events rs ++ events ts from List.map_append] at all
  exact NoteStock.everyPrefix all

theorem fromOrigin {parent : Quote.Parent} (keys : xs.Nodup)
    (ok : execute xs (initial parent) rs = some q) :
    ∃ m hidden, run empty (programAt 0 rs) = some m ∧
      AccountJournal.balances m.accounts = q.state.accounts ∧
      TotalWords.book m.totals = q.state.pool ∧
      TotalWords.hidden m.totals = some hidden ∧ value hidden = balance q.book.live ∧
      totalOf (AccountJournal.balances m.accounts) xs + value hidden + burns rs =
        issued .fast rs.length := by
  have path := executed ok
  obtain ⟨m,done,accounts,pool⟩ := path.replay keys
  obtain ⟨v,words,exactValue,_⟩ := path.wordBalance keys done
  refine ⟨m,v,done,accounts,pool,words,exactValue,?_⟩
  rw [exactValue]
  exact (path.storedSupply keys done).1

#print axioms Trace.stock
#print axioms Trace.bounds
#print axioms Trace.replay
#print axioms Trace.wordBalance
#print axioms Trace.storedSupply
#print axioms equalHeight
#print axioms noUnfundedPayout
#print axioms fromOrigin

end Ghost.PrivateSettlement

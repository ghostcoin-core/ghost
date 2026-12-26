import StateReady

namespace Ghost.StateFinal

variable {a : Account} {t : Table} {entries : Writes}

def complete (v : View) (tx : Tx) (dirty : Bool) : View :=
  if tx.destruct || (dirty && tx.clearEmpty && tx.empty) then ⟨false,zeroes⟩
  else ⟨v.live,patch v.values tx.writes⟩

theorem finish (h : Well a) (tx : Tx) (created : Bool)
    (valid : a.live = false → tx.writes = [])
    (batchResult : BatchOK a.cleared a.cells tx.writes t entries) :
    let dirty := created || tx.destruct || tx.touched || !entries.isEmpty
    Well (nodeFinish a tx dirty t) ∧
    view (nodeFinish a tx dirty t) = complete (view a) tx dirty := by
  intro dirty
  cases live : a.live with
  | false =>
    have same : book t = book a.cells := by rw [batchResult.value,valid live]; rfl
    have keptState := preserved h ⟨batchResult.good,batchResult.reach,same⟩
    have off : (a.live && dirty) = false := by simp [live]
    simp only [nodeFinish,off,Bool.false_eq_true,↓reduceIte]
    refine ⟨keptState.1,keptState.2.trans ?_⟩
    unfold complete
    split <;> simp [view,live,h.missing live,valid live,patch]
  | true =>
    cases d : dirty with
    | false =>
      have no : tx.destruct = false ∧ entries = [] := by
        simp [dirty] at d
        exact ⟨d.1.1.2,d.2⟩
      have same := batchResult.noLog no.2
      have keptState := preserved h ⟨batchResult.good,batchResult.reach,same⟩
      simp only [nodeFinish,Bool.and_false,Bool.false_eq_true,↓reduceIte]
      refine ⟨keptState.1,keptState.2.trans ?_⟩
      simp [complete,view,no.1,← batchResult.value,same]
    | true =>
      have on : (a.live && true) = true := by simp [live]
      simp only [nodeFinish,on,Bool.true_and,↓reduceIte,complete]
      split
      · exact removed a
      · obtain ⟨g,v⟩ := kept live batchResult.good
        exact ⟨g,v.trans (by simp [view,live,batchResult.value])⟩

theorem transaction (source : Backend) (h : Well a) (tx : Tx) :
    Well (nodeTx source a tx) ∧ view (nodeTx source a tx) = expected (view a) tx := by
  obtain ⟨well,live,values,valid⟩ := preparation h tx
  cases failed : tx.reverted with
  | true =>
    simp only [nodeTx,expected,failed,↓reduceIte]
    split
    · exact ⟨h,rfl⟩
    next no =>
      have r := preserved well (revertBatch source well.good tx.writes)
      exact ⟨r.1,r.2.trans (by simp [opened,no])⟩
  | false =>
    have done := finish well tx (openNeeded a tx) valid (batch source well.good tx.writes)
    simp only [nodeTx,failed,Bool.false_eq_true,↓reduceIte]
    refine ⟨done.1,done.2.trans ?_⟩
    simp only [complete,quietBatch source well.good,view,live,values,expected,failed,
      openNeeded,Bool.false_eq_true,↓reduceIte]

theorem readback (source : Backend) (h : Well a) (k : Key) :
    get source a k = (view a).values k ∧ getCommitted source a k = (view a).values k := by
  cases live : a.live with
  | true =>
    simp only [get,getCommitted,live,↓reduceIte,(latestRead source (h.good k)).value,
      (committedRead source (h.good k)).value,view,book,h.settled]
    trivial
  | false => simp [get,getCommitted,live,view,h.missing live,zeroes]

theorem finalRead (source read : Backend) (h : Well a) (tx : Tx) (k : Key) :
    let next := nodeTx source a tx
    get read next k = (expected (view a) tx).values k ∧
    getCommitted read next k = (expected (view a) tx).values k := by
  obtain ⟨well,result⟩ := transaction source h tx
  rw [← result]
  exact readback read well k

theorem reverted (source : Backend) (h : Well a) (tx : Tx)
    (failed : tx.reverted = true) :
    view (nodeTx source a tx) = view a := by
  rw [(transaction source h tx).2]
  simp [expected,failed]

theorem selfDestruct (source : Backend) (h : Well a) (tx : Tx)
    (ok : tx.reverted = false) (destroyed : tx.destruct = true) :
    view (nodeTx source a tx) = ⟨false,zeroes⟩ := by
  rw [(transaction source h tx).2]
  simp [expected,ok,destroyed]

theorem resurrect (source : Backend) (h : Well a) (tx : Tx)
    (ok : tx.reverted = false) (destroyed : tx.destruct = true) (xs : Writes) :
    view (nodeTx source (nodeTx source a tx) {create := true,writes := xs}) =
      ⟨true,patch zeroes xs⟩ := by
  rw [(transaction source (transaction source h tx).1 _).2,selfDestruct source h tx ok destroyed]
  simp [expected]

end Ghost.StateFinal

#print axioms Ghost.StateFinal.finish
#print axioms Ghost.StateFinal.transaction
#print axioms Ghost.StateFinal.readback
#print axioms Ghost.StateFinal.finalRead
#print axioms Ghost.StateFinal.reverted
#print axioms Ghost.StateFinal.selfDestruct
#print axioms Ghost.StateFinal.resurrect

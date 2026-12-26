import HistoryRecordAPI

namespace Ghost.HistoryRecords

-- Every successful operation refers to a real, accepted input, even
-- with interleaved ignored logs, two-part reveals and empty receipts.
def authorized (xs : List Event) (row : Output) :=
  .item row.source ∈ xs ∧ ∃ ps, route row.source.header = some ps ∧ row.part ∈ ps

theorem accepted (xs : List Event) (rows : List Output) (ok : direct xs = .records rows) :
    ∀ row ∈ rows, authorized xs row := by
  induction xs generalizing rows with
  | nil => simp [direct] at ok; simp [ok]
  | cons a xs ih =>
    cases a with
    | missing => cases ok
    | gap =>
      intro row mem
      obtain ⟨seen,rest⟩ := ih rows ok row mem
      exact ⟨List.mem_cons_of_mem _ seen,rest⟩
    | item x =>
      rw [direct] at ok
      cases tagged : route x.header with
      | none => simp [tagged] at ok
      | some ps =>
        cases later : direct xs with
        | failure => simp [tagged,later,prepend] at ok
        | records ys =>
          simp [tagged,later,prepend] at ok
          subst rows
          intro row mem
          rcases List.mem_append.mp mem with here|there
          · obtain ⟨p,part,rfl⟩ := List.mem_map.mp here
            exact ⟨List.mem_cons_self,ps,tagged,part⟩
          · obtain ⟨seen,rest⟩ := ih _ later _ there
            exact ⟨List.mem_cons_of_mem _ seen,rest⟩

-- The physical slice capacity and the payload bytes are external
-- parameters. No assumption about Go's growth factor is needed.
def requests (build : Output → Request) (rows : List Output) :=
  (rows.filter (·.part.salted)).map build

theorem returnedSalts (g : Growth) (rs : Input) (rows : List Output)
    (ok : runAPI g rs = .records rows) (build : Output → Request)
    (size : ∀ row ∈ rows, (build row).input.length = row.source.header.size)
    (m : Memory) :
    let salted := rows.filter (·.part.salted)
    let ws := writes initial (requests build rows)
    (ws.map Prod.fst).Nodup ∧
    ws.map Prod.snd = salted.map (fun row => (build row).input.drop (row.part.offset+row.part.width)) ∧
    (∀ w ∈ ws, w.2.length = saltSize ∧ (ws.foldl store m) (.stored w.1) = w.2) ∧
    ∀ i, (ws.foldl store m) (.wire i) = m (.wire i) := by
  rw [apiOrder] at ok
  have parts := accepted _ _ ok
  have proper : ∀ row ∈ rows.filter (·.part.salted),
      (saltBytes (build row)).length = saltSize ∧
      saltBytes (build row) = (build row).input.drop (row.part.offset+row.part.width) := by
    intro row mem
    obtain ⟨seen,salted⟩ := List.mem_filter.mp mem
    obtain ⟨_,ps,tagged,part⟩ := parts row seen
    exact saltWidth _ _ _ _ tagged part salted (size row seen)
  obtain ⟨distinct,values,copied,same⟩ := allCopies m (requests build rows)
  dsimp only
  refine ⟨distinct,?_,?_,same⟩
  · rw [values,requests,List.map_map]
    exact List.map_congr_left (fun row mem => (proper row mem).2)
  · intro w mem
    refine ⟨?_,copied w mem⟩
    have inWrites := List.mem_map_of_mem (f := Prod.snd) mem
    rw [values,requests,List.map_map] at inWrites
    obtain ⟨row,inRows,eq⟩ := List.mem_map.mp inWrites
    rw [← eq]
    exact (proper row inRows).1

#print axioms accepted
#print axioms returnedSalts

end Ghost.HistoryRecords

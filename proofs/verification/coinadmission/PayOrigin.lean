import PayHistory

namespace Ghost.CoinAdmission
open CoinRecovery

-- A refresh can retain an existing opening. New openings must come
-- from the scan's ordered receipt decisions.
theorem appended {m : Matches} {c : Coin} {d : Decision}
    (row : c ∈ (observe m d).coins) : c ∈ m.coins ∨ d = .keep c := by
  cases d with
  | skip | discard => exact .inl row
  | keep other =>
    cases e : first m other.marker with
    | some => exact .inl (by simpa [observe,e] using row)
    | none =>
      simp [observe,e] at row
      rcases row with old | rfl
      · exact .inl old
      · exact .inr rfl

theorem retainedOrOpened {m : Matches} {c : Coin} {ds : List Decision}
    (row : c ∈ (collect m ds).coins) : c ∈ m.coins ∨ .keep c ∈ ds := by
  induction ds generalizing m with
  | nil => exact .inl row
  | cons d ds ih =>
    change c ∈ (collect (observe m d) ds).coins at row
    rcases ih row with mem | created
    · rcases appended mem with stored | rfl
      · exact .inl stored
      · exact .inr List.mem_cons_self
    · exact .inr (List.mem_cons_of_mem _ created)

def Source (bs : List Packet) (c : Coin) :=
  ∃ b ∈ bs, ∃ r ∈ b.records, inspectNote b.atBlock.height r = .keep c

theorem fromDecision {s : Snapshot} {bs : List Packet} {c : Chain} {h : History} {session : Session}
    (read : (refresh session c bs).2 = .history h) (record : Represents s h) :
    s.coin ∈ session.saved.snapshot.data.book.coins ∨ Source bs s.coin := by
  have mem := record.member
  rw [(tipStamped read).2.2] at mem
  rcases retainedOrOpened mem with old | added
  · exact .inl old
  · obtain ⟨block,inside,rows⟩ := List.mem_flatMap.mp added
    obtain ⟨r,inBlock,decided⟩ := List.mem_map.mp rows
    exact .inr ⟨block,inside,r,inBlock,decided⟩

theorem initialSource {s : Snapshot} {bs : List Packet} {c : Chain} {h : History} {network id genesis : Nat}
    (read : (refresh (initial network id genesis) c bs).2 = .history h)
    (record : Represents s h) : Source bs s.coin := by
  rcases fromDecision read record with impossible | seen
  · exact False.elim (List.not_mem_nil impossible)
  · exact seen

-- For a commit, the receipt's value is checked against the opened
-- amount. A remainder event supplies no amount, so the opened amount
-- and the observed commitment reconstruction are the available link.
theorem receiptBudget {made fresh : Snapshot} {t : Terms} {h : History}
    {bs : List Packet} {c : Chain} {network id genesis : Nat} {r : Reply} {x : RevealEncoding.Coin}
    (read : (refresh (initial network id genesis) c bs).2 = .history h)
    (record : Represents made h) (wf : WellFormed r) (observed : x = handoff made fresh t r)
    (bound : made.coin.amount ≤ limit) (recipient : t.recipient < 256^20)
    (approved : (run (approval made t)).error = none)
    {digest : Bytes → Bytes} {proof bytes : Bytes} {ticket : RevealEncoding.Pending}
    (ok : x.tracked digest proof = .ok (bytes,ticket)) :
    let total := value ((bytes.drop 127).take 32) + (request made t).change +
      value ((bytes.drop 159).take 32)
    ∃ b ∈ bs, ∃ row ∈ b.records, ∃ note,
      readNote row.attempts = .opened note ∧ note.coinTag = true ∧
      note.rebuilt = some (row.leaf,made.coin.marker) ∧ note.amount = total ∧
      row.tree = made.coin.tree ∧ row.position = made.coin.position ∧ row.leaf = made.coin.leaf ∧
      b.atBlock.height = made.coin.height ∧ note.number = made.coin.number ∧
      ∀ salt amount, row.event = .commit salt amount → amount = total ∧ salt = note.salt := by
  obtain ⟨b,inside,row,mem,kept⟩ := initialSource read record
  obtain ⟨note,k,opened,coinTag,agrees,rebuilt,fields⟩ := (openedIff ..).mp kept
  have eq := (packetBudget wf observed bound recipient approved ok).2.2.2.2.1
  dsimp only
  rw [eq,← fields]
  refine ⟨b,inside,row,mem,note,opened,coinTag,rebuilt,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro salt amount commit
  simp [commit,agreed] at agrees
  exact ⟨agrees.2,agrees.1⟩

#print axioms appended
#print axioms retainedOrOpened
#print axioms fromDecision
#print axioms initialSource
#print axioms receiptBudget

end Ghost.CoinAdmission

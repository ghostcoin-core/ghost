import EraLink
import CodecWork

namespace Ghost.EraArchive
open Ghost.ReceiptImport

def opened (outputs : List EraCodec.Output) : List (EraCodec.Streams Nat) :=
  outputs.filterMap fun out => out.value.map (EraCodec.Streams.map EraCodec.Start.source)

theorem sectionsRead {α : Type} (decode : Nat → EraCodec.Streams EraCodec.Start → Option α)
    (outputs : List EraCodec.Output) (rs : List α)
    (collected : EraCodec.collect decode outputs = some rs) :
    (opened outputs).length = rs.length := by
  induction outputs generalizing rs with
  | nil => contradiction
  | cons out outputs ih =>
    obtain ⟨more, n, i, err, streams⟩ := out
    cases more with
    | false =>
      cases outputs <;> cases err <;> cases streams <;> simp [EraCodec.collect] at collected
      subst rs
      rfl
    | true =>
      cases err <;> cases streams <;> simp only [EraCodec.collect] at collected <;> try contradiction
      obtain ⟨row, _, tail⟩ := Option.bind_eq_some_iff.mp collected
      obtain ⟨rest, success, result⟩ := Option.bind_eq_some_iff.mp tail
      cases result
      exact congrArg Nat.succ (ih rest success)

variable {H B E : Type} (d : EraCodec.Decoding H B Block Group E) (v : Inspect)

def storageBytes (typed : Bool) (ss : List Source) :=
  (ss.map fun s => EraCodec.scratchBytes typed (opened (steps true s))).sum

theorem allStreams (s : Source) (a : Input) (read : decodeFile d v true s = some a) :
    (opened (steps true s)).length = a.rows.length := by
  unfold decodeFile at read
  obtain ⟨rs, collected, eq⟩ := Option.bind_eq_some_iff.mp read
  cases eq
  exact sectionsRead _ _ _ collected

theorem fileCost (s : Source) (a : Input) (read : decodeFile d v true s = some a)
    (i : Nat) (c : Cursor) (ok : openFile i c a) :
    storageBytes true [s] = 426090 ∧ storageBytes false [s] = 426090 * s.count := by
  have n := allStreams d v _ _ read
  have accepted := acceptedFileCount d v s a read i c ok
  rw [ok.2.2.2.2.1, (oneCount d v _ _ read).1] at n
  simp only [storageBytes, List.map_singleton, List.sum_cons, List.sum_nil, Nat.add_zero]
  cases xs : opened (steps true s) with
  | nil =>
    rw [xs, List.length_nil] at n
    have := accepted.2.1
    omega
  | cons x xs' =>
    rw [xs, List.length_cons] at n
    rw [← n]
    exact EraCodec.payloadBuffers x xs'

theorem sequenceCost (ss : List Source) (ins : List Input)
    (decoded : decodeFiles d v true ss = some ins) (f : Nat) (c : Cursor)
    (ok : sequence f c ins) :
    storageBytes true ss = 426090 * ss.length ∧
    storageBytes false ss = 426090 * (ss.map Source.count).sum := by
  induction ss generalizing ins f c with
  | nil => simp [storageBytes]
  | cons s ss ih =>
    rw [decodeFiles] at decoded
    obtain ⟨a, read, tail⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨rest, got, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨valid, more⟩ := ok
    have one := fileCost d v s a read _ _ valid
    have next := ih rest got _ _ more
    simp only [storageBytes, List.map_nil, List.sum_nil, Nat.add_zero,
      List.map_cons, List.sum_cons, List.length_cons] at one next ⊢
    omega

#print axioms sectionsRead
#print axioms allStreams
#print axioms fileCost
#print axioms sequenceCost

end Ghost.EraArchive

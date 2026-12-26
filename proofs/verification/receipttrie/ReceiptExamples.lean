import ReceiptChecks
import ReceiptObserved

namespace Ghost.ReceiptTrie

open Observed

theorem topicCases : topics.length = 8 ∧
    topics.all (fun (input, output) => visitTopics input == output) = true := by
  decide

theorem keyCases : keys.length = 28 ∧ keys.all (fun (i, p) => indexKey i == p && key i == p) = true := by
  decide

theorem rankCases : positions.length = 42 ∧ positions.all (fun (n, r, i) => slot n r == i && rank n i == r) = true := by
  decide

theorem headerCases : headers.length = 20 ∧
    headers.all (fun (base, n, offset, bytes) => fill base n == (offset, bytes) && header base n == bytes) = true := by
  decide

theorem pathCases : paths.length = 16 ∧
    paths.all (fun (leaf, p, wire) => encodePath leaf p == wire && string (compact leaf p) == wire) = true := by
  decide

-- A directed table of distinct node bytes. The driver supplies [i+1;32]
-- for table row i. A missing encoding maps past the final row.
def token (table : List Bytes) (input : Bytes) :=
  List.replicate 32 (table.idxOf input + 1)

def compareRoot (values : List Bytes) (order : List Nat) (table : List Bytes) (digest : Bytes) :=
  let n := values.length
  let reader := lookup n (fun i => values[i]!)
  let result := root true (token table) empty [99] reader ((visits n).map indexKey)
  adapters n == order && result == digest

def compareInterval (start : Nat) (values : List Bytes) (table : List Bytes) (wire : Bytes) :=
  let atIndex := fun p =>
    match (List.range values.length).find? (fun i => key (start + i) == p) with
    | none => []
    | some i => values[i]!
  let inputs := (List.range' start values.length).map indexKey
  build true (token table) atIndex [99] 19 [] inputs == wire

set_option maxHeartbeats 2000000 in
theorem rootCases : roots.length = 8 ∧
    roots.all (fun (vs, order, trace, result) => compareRoot vs order trace result) = true := by
  decide

set_option maxHeartbeats 2000000 in
theorem intervalCases : intervals.length = 4 ∧
    intervals.all (fun (start, vs, trace, result) => compareInterval start vs trace result) = true := by
  decide

end Ghost.ReceiptTrie

#print axioms Ghost.ReceiptTrie.topicCases
#print axioms Ghost.ReceiptTrie.keyCases
#print axioms Ghost.ReceiptTrie.rankCases
#print axioms Ghost.ReceiptTrie.headerCases
#print axioms Ghost.ReceiptTrie.pathCases
#print axioms Ghost.ReceiptTrie.rootCases
#print axioms Ghost.ReceiptTrie.intervalCases

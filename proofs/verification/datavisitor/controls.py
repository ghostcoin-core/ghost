"""Deliberately changed visitor rules and incorrect semantic claims."""

COMMIT = "callback supplied (event [[1]] (List.replicate 436 0)) ≠ .bad"
SPEND = "callback supplied (event [[2],[7]] (1 :: List.replicate 20 6)) = .spend [7] 1"

# Each change acts on a private copy of the staged data callback. It must
# change exactly one Lean fragment and also a compiled observation.
CHANGES = (
    ("Status", "if !succeeded {", "if succeeded {", "Bool) := s", "Bool) := !s", "paidData false = false"),
    ("CommitTag", "tag == &commit", "tag != &commit", "tag = o.commitTag", "tag ≠ o.commitTag", COMMIT),
    ("SpendTag", "tag == &reveal", "tag != &reveal", "tag = o.spendTag", "tag ≠ o.spendTag", SPEND),
    ("CommitSize", "4 + 4 + 32 + NOTE_BYTES", "4 + 5 + 32 + NOTE_BYTES",
     "d.length = 436", "d.length = 437", COMMIT),
    ("SpendSize", "bytes.len() == 1 + 20", "bytes.len() == 1 + 19", "d.length = 21", "d.length = 20", SPEND),
    ("CommitGate", "bytes.len() == COMMIT_BYTES", "bytes.len() > COMMIT_BYTES",
     "d.length = 436", "d.length > 436", COMMIT),
    ("SpendGate", "bytes.len() == 1 + 20", "bytes.len() > 1 + 20", "d.length = 21", "d.length > 21", SPEND),
    ("Marker", "[tag, marker] if tag", "[marker, tag] if tag", "[tag,marker]", "[marker,tag]", SPEND),
    ("Offset", "match bytes[0]", "match bytes[1]", "spendCode (code d)", "spendCode (code (d.drop 1))", SPEND),
    ("Reveal", "1 => DataPurpose::Reveal", "3 => DataPurpose::Reveal", "n = 1", "n = 3", "spendCode 1 = some 1"),
    ("Revoke", "2 => DataPurpose::Revoke", "3 => DataPurpose::Revoke", "n = 2", "n = 3", "spendCode 2 = some 2"),
    ("FieldOrder", "note: data.take(), salt: Some(Salt::from_bytes(data.take()))",
     "salt: Some(Salt::from_bytes(data.take())), note: data.take()",
     "bs 40 noteBytes) (some (part bs 420", "bs 56 noteBytes) (some (part bs 40",
     "(dataRow (List.replicate 40 0 ++ [7] ++ List.replicate 395 0)).note.head? = some 7"),
)

# These edits leave the visitor fragment intact but must fail the digest
# check covering the surrounding receipt parser and recovery state machine.
RESIDUAL = (
    ("Adapter", "logs.rs", "receipts.iter().map(AsRef::as_ref)", "receipts.iter().rev().map(AsRef::as_ref)"),
    ("Root", "logs.rs", "if &receipts_root(&bytes) != expected", "if &receipts_root(&bytes) == expected"),
    ("Order", "logs.rs", "checked.into_iter().enumerate()", "checked.into_iter().rev().enumerate()"),
    ("Address", "logs.rs", "if address == account", "if address != account"),
    ("End", "logs.rs", "fields.end().map_err(bad)?;", "let _ = fields.end();"),
    ("Slice", "logs.rs", "self.0 = rest;", "self.0 = head;"),
    ("MarkerError", "refresh.rs", "if spend_error.is_none()", "if spend_error.is_some()"),
    ("Retry", "refresh.rs", "self.spends.rewind(self.keep)", "self.spends.rewind(0)"),
    ("First", "data.rs", "if prior != record", "if prior == record"),
)

EXAMPLES = """
open Ghost.HeaderParse Ghost.DataVisitor
def supplied : Inputs := ⟨[0],[1],[2],[],fun _ => .foreign,fun _ => []⟩
def event (ts : List Bytes) (d : Bytes) : Ghost.ReceiptRead.Visit := ⟨0,true,⟨[0],ts,d⟩⟩
"""

FALSE_CLAIMS = (
    ("Failed", "callback supplied ⟨0,false,⟨[0],[[1]],List.replicate 436 0⟩⟩ ≠ .bad",
     "accepting an unsuccessful data log"),
    ("Short", "callback supplied (event [[1]] (List.replicate 435 0)) ≠ .bad", "a missing salt byte"),
    ("Extra", "callback supplied (event [[1],[9]] (List.replicate 436 0)) ≠ .bad", "a second commit topic"),
    ("Missing", "callback supplied (event [[2]] (1 :: List.replicate 20 0)) ≠ .bad", "a missing spend marker"),
    ("Long", "callback supplied (event [[2],[4]] (2 :: List.replicate 21 0)) ≠ .bad", "an oversized party"),
    ("Code", "spendCode 3 = some 2", "a third spend purpose"),
    ("Change", "callback supplied (event [[2],[9]] (2 :: List.replicate 20 1)) = .spend [9] 1",
     "a revocation reported as a reveal"),
    ("Swap", "(dataRow (List.replicate 40 0 ++ [7] ++ List.replicate 395 0)).salt = some (List.replicate 16 7)",
     "taking a salt from the note"),
    ("Marker", "integer (rep 7) = integer (rep 8)", "two distinct 32-byte marker values agreeing"),
    ("Abort", "callbacks true [.spend [3] 1,.append (dataRow []),.spend [2] 2] = (4,[])",
     "losing the visible prefix on append refusal"),
    ("Continue", "(callbacks true [.append (dataRow []),.spend [2] 2]).2.length = 2",
     "calling a visitor after append refusal"),
    ("Late", "callbacks false [.spend [3] 1,.bad] = (2,[])", "hiding a prior call on a malformed suffix"),
    ("Root", "observe false false [] = (0,[])", "a wrong root with no receipts"),
    ("Quiet", "observe true false [[]] = (0,[])", "an empty receipt treated as an empty block"),
)

"""Projection changes on private copies and deliberately false conclusions."""

H = "ExtractedHeader.lean"
R = "ExtractedRead.lean"
F = "ExtractedFields.lean"

# Syntax replacement, exact translation replacement and a baseline claim.
CHANGES = (
    ("MinimalByte", H, "payload[0] < 0x80", "payload[0] <= 0x80", "first < 128", "first ≤ 128",
     "¬ redundant false 1 128"),
    ("LengthDigits", H, "size.len() > 4", "size.len() >= 4", "width > 4", "width ≥ 4",
     "¬ invalidLength 1 4"),
    ("Wide", H, "n < 56", "n <= 56", "len < 56", "len ≤ 56", "¬ tooSmall 56"),
    ("LeadingZero", H, "size[0] == 0", "size[0] != 0", "first = 0", "first ≠ 0",
     "invalidLength 0 2"),
    ("Type", R, "Some(0x01..=0x7f)", "Some(0x01..=0x7e)", "x ≤ 127", "x ≤ 126",
     "typed 127 = true"),
    ("Legacy", R, "Some(0xc0..=0xff)", "Some(0xc1..=0xff)", "192 ≤ x", "193 ≤ x",
     "legacy 192 = true"),
    ("Status", R, "[1] => true", "[2] => true", "[1] => some true", "[2] => some true",
     "status [1] = some true"),
    ("Gas", R, "b.len() > 8", "b.len() >= 8", "b.length ≤ 8", "b.length < 8",
     "gasValid (List.replicate 8 1) = true"),
    ("GasZero", R, "b.first() == Some(&0)", "b.first() != Some(&0)", "b.head? ≠ some 0",
     "b.head? = some 0", "gasValid [0] = false"),
    ("Bloom", R, "BLOOM_BYTES: usize = 256", "BLOOM_BYTES: usize = 255", "b.length = 256",
     "b.length = 255", "bloomValid (List.replicate 256 0) = true"),
    ("Address", R, "address.len() != 20", "address.len() != 19", "b.length = 20", "b.length = 19",
     "addressValid (List.replicate 20 1) = true"),
    ("Inline", R, "[[0; 32]; 2]", "[[0; 32]; 1]", "slots : Nat := 2", "slots : Nat := 1",
     "room 1 = true"),
    ("Select", R, "address == account", "address != account", "address = account", "address ≠ account",
     "selected [1] [2] = false"),
    ("Stride", R, "log_index += 1", "log_index += 2", "i + 1", "i + 2", "nextLog 6 = 7"),
    ("TopicCount", R, "topics.len() != 1", "topics.len() != 2", "(n = 1)", "(n = 2)",
     "commitTopics 1 = true"),
    ("Marker", R, "Marker::from_bytes(topics[1])", "Marker::from_bytes(topics[0])",
     "markerSlot : Nat := 1", "markerSlot : Nat := 0", "markerSlot = 1"),
    ("LogWidth", R, "Commit(&'a [u8; SALTED_COMMIT_LOG_BYTES])", "Commit(&'a [u8; SALTED_COMMIT_LOG_BYTES + 1])",
     "commitBytes : Nat := 468", "commitBytes : Nat := 469", "commitBytes = 468"),
    ("DeferredOrder", R, "logs.into_iter().map(CoinLog::record)", "logs.into_iter().rev().map(CoinLog::record)",
     "(xs : List α) := xs", "(xs : List α) := xs.reverse", "heldOrder [11,12] = [11,12]"),
    ("Paid", R, "if !succeeded {", "if succeeded {", "Bool) := succeeded", "Bool) := !succeeded",
     "paid false = false"),
    ("Root", R, "&receipts_root(&bytes) != expected", "&receipts_root(&bytes) == expected",
     "actual = expected", "actual ≠ expected", "rootAgrees [1] [0] = false"),
    ("Head", F, "tree_index: u32::from_be_bytes(self.take()),\n            position: u32::from_be_bytes(self.take()),",
     "position: u32::from_be_bytes(self.take()),\n            tree_index: u32::from_be_bytes(self.take()),",
     "integer (part bs 0 4),integer (part bs 4 4)", "integer (part bs 4 4),integer (part bs 0 4)",
     "(head ([0,0,0,1,0,0,0,7] ++ List.replicate 32 0) [] none).position = 7"),
    ("Amount", F, "let v = data.take();\n                let note = data.take();",
     "let note = data.take();\n                let v = data.take();",
     "(part d 72 noteBytes) (some (part d 452 saltBytes))) (part d 40 32)",
     "(part d 40 noteBytes) (some (part d 452 saltBytes))) (part d 420 32)",
     "(match decode .commit [[1]] (List.replicate 40 0 ++ [3] ++ List.replicate 427 0) with "
     "| .commit _ a => a.head? | _ => none) = some 3"),
)

RESIDUAL = (
    ("OuterEnd", "outer.end().map_err(bad)?;", "let _ = outer.end();"),
    ("FieldsEnd", "fields.end().map_err(bad)?;", "let _ = fields.end();"),
    ("LogEnd", "log.end().map_err(bad)?;", "let _ = log.end();"),
    ("Spill", "spilled.extend_from_slice(&pair);", "spilled.extend_from_slice(&pair[1..]);"),
    ("Visit", "visit(log_index, succeeded, topics, data)?", "visit(log_index, succeeded, &[], data)?"),
    ("OldPad", "out[..REVEAL_NOTE_BYTES].copy_from_slice(note)", "out[..REVEAL_NOTE_BYTES].fill(0)"),
    ("Slice", "self.0 = rest;", "self.0 = head;"),
    ("Source", "receipts.iter().map(AsRef::as_ref)", "receipts.iter().rev().map(AsRef::as_ref)"),
    ("TopicGuard", "if *first == k(TAG_COMMIT_RECEIPT", "if *first != k(TAG_COMMIT_RECEIPT"),
    ("CommitWidth", "let data = data.try_into().map_err(|_| \"a commit log's",
     "let data = data.get(1..).unwrap_or(&[]).try_into().map_err(|_| \"a commit log's"),
    ("ReaderTake", "self.rest.len() < n", "self.rest.len() <= n"),
    ("ShortBranch", "Ok(Self::ShortReveal(data, marker))", "Ok(Self::ShortReveal(data, Marker::from_bytes([0; 32])))"),
)

# Run only changes with ordinary typed outputs on the same fixture set.
COMPILED = {"Type", "Gas", "Stride", "Marker", "Head", "Amount", "Spill"}

FALSE_CLAIMS = (
    ("PartialBlock", "(holdBlock id (fun _ => [1]) [1] coinAccount knownTags [wire7,wire12]).isSome = true",
     "releasing checked rows before a malformed later receipt"),
    ("HeldMarker", "(match Held.record ⟨.reveal,List.replicate 472 0,[3]⟩ with "
     "| .reveal _ m _ _ => m | _ => []) = []", "losing the copied reveal marker"),
    ("TypeZero", "strip [0,192] = some [192]", "a zero transaction type prefix"),
    ("StatusZero", "status [0] = some false", "a literal zero status"),
    ("Whole", "readHead wire26 ≠ none", "bytes following the outer receipt"),
    ("Count", "(readReceipt coinAccount (fun _ => true) wire7).cursor = 2",
     "counting only selected logs"),
    ("Position", "((readReceipt coinAccount (fun _ => true) wire7).calls.head?.map Visit.index) = some 0",
     "renumbering selected logs"),
    ("Failed", "(one coinAccount knownTags wire9).isSome = true", "a failed receipt with coin events"),
    ("ZeroTopic", "(one coinAccount knownTags wire10).isSome = true", "a coin log without a topic"),
    ("Short", "(one coinAccount knownTags wire12).isSome = true", "a truncated commit log"),
    ("OnlyTwo", "(readTopics [128,128]).isSome = true", "empty string topics"),
    ("Spilled", "contents ([[1],[2],[3],[4]].foldl push emptyBuffer) = [[3],[4]]",
     "discarding the inline pair after a spill"),
    ("IgnoreUnrelated", "(readReceipt coinAccount (fun _ => true) wire42).stop = .done",
     "ignoring a malformed late topic in an unrelated log"),
    ("Interrupted", "(readReceipt dataAccount (fun _ => false) wire46).stop = .malformed",
     "reading past a visitor refusal"),
    ("NoPrefix", "(readReceipt dataAccount (fun _ => true) wire45).calls.isEmpty = true",
     "discarding prior callback observations on a later error"),
    ("CoinAlias", "selectLayout ⟨[1],[1],[2]⟩ [[1],[4]] 472 = some .reveal",
     "falling through a matched commit tag"),
    ("Unpaid", "observedBlock false [wire0] = some []", "ignoring a root mismatch"),
    ("OldSalt", "(match decode .shortReveal [[1],[2]] (List.replicate 248 0) with "
     "| .reveal row _ _ _ => row.salt | _ => none) = some []", "inventing a salt on an older reveal"),
    ("ShortNote", "(match decode .shortReveal [[1],[2]] (List.replicate 248 0) with "
     "| .reveal row _ _ _ => row.note.length | _ => 0) = 156", "a short tree note without padding"),
)

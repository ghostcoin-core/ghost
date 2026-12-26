"""Changed syntax on isolated copies and false propositions on the original translation."""

NATIVE = "native.rs"
CALLER = "prepare.rs"
COMMIT = "core/ghostpriv/commit.go"
PRIV = "core/ghostpriv/ghostpriv.go"
STATE = "core/state_transition.go"
POOL = "core/txpool/validation.go"

# Label, file, syntax replacement, expected translation change, true baseline.
CHANGES = (
    ("Version", NATIVE, "[0x00, 0x03]", "[0x00, 0x04]", "[0,3]", "[0,4]", "rustVersion = [0,3]"),
    ("Salt", NATIVE, "s.copy_from_slice(salt.as_bytes())", "s.copy_from_slice(tag)",
     "(16,p.salt)", "(16,p.tag)", "(rustPayload ⟨[],[33],[],[44]⟩)[2]? = some 33"),
    ("Note", NATIVE, "START: usize = SALTED_COMMIT_FORMAT_VERSION.len() + 32",
     "START: usize = SALTED_COMMIT_FORMAT_VERSION.len() + 31", "piece w 50 430", "piece w 49 429",
     "rustNote (List.replicate 50 0 ++ [8]) = [8]"),
    ("Cap", NATIVE, "wei > V_MAX", "wei >= V_MAX", "v > rustMax", "v ≥ rustMax",
     "rustAmount rustMax = true"),
    ("Fee", NATIVE, "value == DATA_RESERVE_WEI", "value != DATA_RESERVE_WEI",
     "v = rustReserve", "v ≠ rustReserve", "rustData rustReserve = true"),
    ("Empty", CALLER, "amount.wei() == 0", "amount.wei() != 0", "decide (v = 0)", "decide (v ≠ 0)",
     "rustPrepare .coinV2 ⟨[1],[],[],[2]⟩ 0 = none"),
    ("Reserved", CALLER, "|| tag == ZERO_TAG {\n        return Err(DataError",
     "&& tag == ZERO_TAG {\n        return Err(DataError",
     ".dataV2 =>\n    if !nonzero p.fp ||", ".dataV2 =>\n    if !nonzero p.fp &&",
     "rustPrepare .dataV2 ⟨[1],[],[],[0]⟩ 0 = none"),
    ("Operands", NATIVE, "&COIN_V2, fingerprint.as_bytes(), &amount.to_bytes()",
     "&COIN_V2, &amount.to_bytes(), fingerprint.as_bytes()", "p.fp ++ rustWord v", "rustWord v ++ p.fp",
     "rustLeaf (fun xs _ => ⟨(xs[27]?.getD 0)%256, Nat.mod_lt _ (by decide)⟩) "
     ".coinV2 ⟨[12],[],[],[]⟩ 1 0 = 12"),
    ("Fingerprint", COMMIT, "data[2:34]", "data[1:33]", "piece w 2 34", "piece w 1 33",
     "(goFields [0,3,9]).fp = [9]"),
    ("GoNote", COMMIT, "data[34+SaltSize:34+SaltSize+NoteSize]", "data[33+SaltSize:33+SaltSize+NoteSize]",
     "piece w 50 430", "piece w 49 429", "(goFields (List.replicate 50 0 ++ [8])).note = [8]"),
    ("ZeroF", COMMIT, "return nil, ErrCommitZeroF", "return nil, ErrCommitLookupTag",
     "p.fp then .zeroF", "p.fp then .zeroTag",
     "goParse .coinV2 ([0,3] ++ List.replicate 444 0) none = .zeroF"),
    ("Positive", COMMIT, "value.Sign() <= 0", "value.Sign() < 0", "v ≤ 0", "v < 0",
     "goAmount .coinV2 (some 0) = .amount"),
    ("Limit", PRIV, "Lsh(uint256.NewInt(1), 96)", "Lsh(uint256.NewInt(1), 95)", "2^96 - 1", "2^95 - 1",
     "goAmount .coinV2 (some (2^95)) = .ok"),
    ("Reserve", COMMIT, "value.Cmp(DataReserve.ToBig()) != 0", "value.Cmp(DataReserve.ToBig()) < 0",
     "v ≠ (goReserve", "v < (goReserve", "goAmount .dataV2 (some 250000000000000001) = .reserve"),
    ("Pool", POOL, "*to == ghost.DataCommitEntryAddress", "*to != ghost.DataCommitEntryAddress",
     "else if to = some goDataEntry then goParse .dataV2 w v else goParse .coinV2 w v\ndef goState",
     "else if to ≠ some goDataEntry then goParse .dataV2 w v else goParse .coinV2 w v\ndef goState",
     "goPool (some goCoinEntry) ([0,3] ++ List.replicate 444 1) (some 1) = .ok"),
    ("Gas", STATE, "msg.GasLimit < gas", "msg.GasLimit <= gas", "limit < g", "limit ≤ g",
     "goState (some goCoinEntry) [] none (some 1) 1 = .frame"),
    ("Route", STATE, "ghostpriv.ParseDataCommit(msg.Data, msg.Value)", "ghostpriv.ParseCommit(msg.Data, msg.Value)",
     "then goParse .dataV2 w v else goParse .coinV2 w v\ndef goLeaf",
     "then goParse .coinV2 w v else goParse .coinV2 w v\ndef goLeaf",
     "goState (some goDataEntry) ([0,3] ++ List.replicate 444 1) (some 1) (some 0) 0 = .reserve"),
    ("Assign", STATE, "st.commit = commit", "st.commit = nil",
     "else some (.coinV2,goFields w,some (v.getD 0).toNat)", "else none",
     "(goInstall (some goCoinEntry) ([0,3] ++ List.replicate 444 1) (some 1) (some 0) 0).isSome = true"),
    ("Insufficient", COMMIT, "st.GetBalance(from).Lt(DataReserve)", "st.GetBalance(from).Gt(DataReserve)",
     "balance < goReserve", "balance > goReserve", "goInsufficient .dataV2 1 0 = true"),
    ("Total", COMMIT, "addTotal(st, SlotTotalIn, c.Value)", "addTotal(st, SlotTotalIn, DataReserve)",
     "(v,v,v,p.tag)", "(v,goReserve,v,p.tag)", "(goEffects .coinV2 ⟨[],[],[],[]⟩ 5).2.1 = 5"),
    ("Receipt", COMMIT, "append(data, amountWord(c.Value)...)", "append(data, c.Note[:]...)",
     "leaf ++ fixed 32 v ++ p.note", "leaf ++ p.note ++ p.note",
     "(goReceipt .coinV2 ⟨0,0⟩ (fun _ => 0) ⟨[],[],[],[]⟩ 1).length = 72"),
    ("History", COMMIT, "d[72:72+NoteSize]", "d[71:71+NoteSize]", "piece w 72 452", "piece w 71 451",
     "(goRecorded .coinV2 (List.replicate 72 0 ++ [4])).2.1 = [4]"),
)

# Changes outside the translated expressions must also fail the source check.
RESIDUAL = (
    ("PreparedLeaf", CALLER, "leaf: commit.commitment,", "leaf: commit.commitment.clone(),"),
    ("AmountError", NATIVE, "Err(CommitError::AmountTooLarge)", "Err(CommitError::WrongDataReserve)"),
    ("PoolWrap", POOL, "ErrInvalidCommit, err)", "ErrInvalidCommit, nil)"),
    ("CheckWrap", STATE, "return fmt.Errorf(\"%w: address %v\", err, msg.From.Hex())\n\t\t}\n\t\tst.dataCommit",
     "return err\n\t\t}\n\t\tst.dataCommit"),
    ("Location", PRIV, "res.TreeIndex > math.MaxUint32", "res.TreeIndex >= math.MaxUint32"),
    ("Topics", COMMIT, "ghosttree.K(TagDataCommitReceipt)},", "ghosttree.K(TagCommitReceipt)},"),
)

FALSE_CLAIMS = (
    ("Short", "goFrame (testWire 0 7) = true", "a missing lookup tag"),
    ("OldVersion", "goParse .coinV2 (testWire 0 1) (some 1) = .ok", "an older body version"),
    ("HighByte", "goFrame (testWire 0 2) = true", "a nonzero high version byte"),
    ("Tail", "goFrame (testWire 0 9) = true", "an extra byte"),
    ("WriterChecksFp", "goWrite (publicParts 3) = none", "a fingerprint guard in the raw node writer"),
    ("ZeroConstructor", "rustAmount 0 = false", "a zero ban in Amount::new"),
    ("Priority", "goParse .dataV2 (testWire 5 0) none = .reserve", "a reserve error before public fields"),
    ("Overflow", "goAmount .coinV2 (some (2^256 + 1)) = .ok", "retaining just the low word"),
    ("Boundary", "goAmount .coinV2 (some (2^96)) = .ok", "acceptance at the exclusive upper bound"),
    ("AbsentValue", "goAmount .dataV2 none = .ok", "an implied data reserve"),
    ("Bypass", "goPool none [] none = .frame", "parsing a contract creation"),
    ("LimitFirst", "goState (some goDataEntry) [] none (some 2) 1 = .frame", "parsing before gas"),
    ("GasError", "goState (some goCoinEntry) [] none none 1 = .gas", "a limit check after intrinsic error"),
    ("TagOnly", "goParse .coinV2 (testWire 2 0) (some 1) = .zeroTag", "checking only the first tag byte"),
    ("SilentFields", "goParse .dataV2 (testWire 6 0) (some 250000000000000000) = .zeroF",
     "a nonzero requirement on the salt or note"),
    ("DataAmount", "(goReceipt .dataV2 ⟨0,0⟩ (fun _ => 0) (publicParts 0) goReserve).length = 468",
     "a serialized amount in a data receipt"),
    ("ReceiptTag", "(goRecorded .coinV2 (goReceipt .coinV2 ⟨0,0⟩ (fun _ => 0) (publicParts 0) 1)).2.2 = "
     "(publicParts 0).tag", "substitution of the lookup tag for the public salt"),
)

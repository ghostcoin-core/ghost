"""Behavioral changes of selected Rust expressions and contrary kernel examples."""

EXAMPLES = """
open Ghost Ghost.CoinVisitor Ghost.CoinRecovery
def contents : Contents := ⟨2,30,true,1,some (7,19)⟩
def sample : Inputs :=
  ⟨[],⟨[11],[12],[13]⟩,fun _ => [1],
    fun a => if a.note.head? = some 1 then .opened contents else .unrelated,
    fun _ note => if note.head? = some 1 then .opened contents else .malformed⟩
def leaf : ReceiptRead.Appended := ⟨1,2,[7],[1] ++ List.replicate 379 0,some [1]⟩
def boundary : ReceiptRead.Appended := {leaf with tree := 255,position := 4294967295}
def badTail : ReceiptRead.Appended := {leaf with note := List.replicate 156 0 ++ [1]}
def c : ReceiptRead.Record := .commit leaf [30]
def r : ReceiptRead.Record := .reveal {leaf with position := 3,salt := none} [17] [41] [8]
def h : InputBlock := ⟨⟨1,11⟩,200,1,[1],[],true,true,true,true⟩
"""

CHANGES = (
    ("Order", "for record in checked {", "for record in checked.collect::<Vec<_>>().into_iter().rev() {",
     "rs.map (lower o)", "rs.reverse.map (lower o)",
     "(transfer sample [c,r]).map Record.position = [2,3]"),
    ("Stride", "TREE_POSITIONS: u64 = 1 << 32", "TREE_POSITIONS: u64 = 1 << 31",
     "a.tree * 4294967296", "a.tree * 2147483648", "insertAt leaf = 4294967298"),
    ("Offset", "checked_add(u64::from(position))", "checked_add(u64::from(position)+1)",
     "+ a.position\n", "+ a.position + 1\n", "insertAt {leaf with tree := 0} = 2"),
    ("Reserved", "(g < NO_POSITION).then_some(g)", "(g <= NO_POSITION).then_some(g)",
     "insertAt a < 1099511627775", "insertAt a ≤ 1099511627775", "admitted boundary = false"),
    ("Marker", ".insert(*marker.as_bytes(), Some(global))",
     ".insert(marker.as_bytes().map(|_| 0), Some(global))",
     "integer ((mark r).getD [])", "integer (List.replicate 32 0)",
     "(lower sample r).event = .reveal 17"),
    ("Amount", "if *v != coin.amount.to_bytes()", "if v.map(|_| 0) != coin.amount.to_bytes()",
     "(integer v)", "(integer (List.replicate 32 0))", "(lower sample c).event = .commit 1 30"),
    ("Salt", "salt: leaf.salt,", "salt: leaf.salt.map(|_| Salt::from_bytes([0; 16])),",
     "integer (a.salt.getD [])", "integer (List.replicate 16 0)", "(lower sample c).event = .commit 1 30"),
    ("Note", "note: leaf.note,", "note: [0; NOTE_BYTES],",
     "attempts o a⟩", "attempts o {a with note := List.replicate 380 0}⟩",
     "(lower sample c).attempts.current = .opened contents"),
    ("PadStart", "note[REVEAL_NOTE_BYTES..].iter()", "note[157..].iter()",
     "a.note.drop 156", "a.note.drop 157", "(attempts sample badTail).padded = false"),
    ("PadByte", "any(|&byte| byte != 0)", "any(|&byte| byte == 0)",
     "any (· != 0)", "any (· == 0)", "(attempts sample leaf).padded = true"),
    ("OldPayload", "Some(read(&note[..REVEAL_NOTE_BYTES]))",
     "Some(read(&note[1..REVEAL_NOTE_BYTES+1]))", "a.note.take 156", "(a.note.drop 1).take 156",
     "(attempts sample leaf).legacy = .opened contents"),
)

# Adjacent logic is fixed by byte pins and its parent proofs. A residual
# edit must leave this translation alone and fail the source digest.
RESIDUAL = (
    ("ReceiptStatus", "native.rs", "if !succeeded {", "if succeeded {"),
    ("Account", "native.rs", "&COIN_TREE_ACCOUNT, |log,", "&DATA_TREE_ACCOUNT, |log,"),
    ("Borrowed", "native.rs", "receipts.iter().map(AsRef::as_ref)", "receipts.iter().rev().map(AsRef::as_ref)"),
    ("Opening", "scan.rs", "let salt = contents.salt;", "let salt = Salt(label(0));"),
    ("Rebuilt", "scan.rs", "if commit.commitment == leaf.commitment", "if commit.commitment != leaf.commitment"),
    ("Branch", "scan.rs", "if height == settled {", "if height < settled {"),
    ("Frontier", "scan.rs", "if self.paths.root() != block.root", "if self.paths.root() == block.root"),
    ("Spent", "scan.rs", "if markers.contains(coin.marker.as_bytes())", "if !markers.contains(coin.marker.as_bytes())"),
)

FALSE_CLAIMS = (
    ("CommitSpends", "addition (lower sample c) = [(19,4294967298)]", "commit as spend"),
    ("RevealAmount", "(lower sample r).event = .commit 0 8", "public payout as remainder"),
    ("RevealMarker", "addition (lower sample r) = [(8,4294967299)]", "payout as marker"),
    ("Position", "addition (lower sample r) = [(17,3)]", "local position as global"),
    ("SkipTree", "global (lower sample c) = 2", "missing tree stride"),
    ("Ordinal", "(transfer sample [c,r,c]).length = 2", "collapsed equal records"),
    ("Origin", "(lower sample c).leaf = 19", "marker as public commitment"),
    ("Padding", "(attempts sample badTail).padded = true", "nonzero padding"),
    ("Incomplete", "(packet sample {h with raw := [[]]}).receipts = true", "empty receipt bytes"),
    ("Root", "(packet sample {h with receiptRoot := [0]}).receipts = true", "different receipt root"),
    ("Empty", "(packet sample h).receipts = false", "empty block with matching root"),
    ("Early", "admitted {boundary with position := 4294967294} = false", "premature position limit"),
    ("Last", "admitted boundary = true", "reserved position"),
    ("Value", "inspectNote 1 (lower sample (.commit leaf [31])) = .keep ⟨2,30,1,2,7,19,1⟩",
     "unmatched commit amount"),
    ("ForeignSalt", "inspectNote 1 (lower sample (.commit {leaf with salt := some [2]} [30])) = "
     ".keep ⟨2,30,1,2,7,19,1⟩", "unmatched salt"),
    ("Legacy", "readNote ⟨.unrelated,false,.opened contents⟩ = .opened contents", "unpadded fallback"),
    ("Failed", "ReceiptRead.coinVisit sample.tags ⟨0,false,⟨[],[[11]],List.replicate 468 0⟩⟩ ≠ none",
     "failed receipt emission"),
    ("Tag", "ReceiptRead.selectLayout sample.tags [[12],[17]] 504 = some .policy", "incorrect policy tag"),
    ("Prior", "spent [(17,2)] 17 = false", "ignored retained spend"),
    ("After", "spent ([] ++ [(17,2)]) 17 = false", "ignored branch spend"),
)

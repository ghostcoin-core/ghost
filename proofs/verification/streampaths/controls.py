"""Controlled substitutions in temporary projection inputs and false Lean claims."""

# Each change must alter exactly the named fragment of the projected program.
# The unmodified program establishes the final claim. The modified one must not.
CHANGES = (
    ("LeftCut", "self.first..right.first", "self.first..self.first",
     "i < cut", "i < low", "sibling 8 9 7 2 1 3 = 9"),
    ("RightCut", "openings[right.first..]", "openings[self.first..]",
     "if cut ≤ i", "if low ≤ i", "sibling 8 9 7 1 1 3 = 9"),
    ("Keep", "first: self.first,", "first: right.first,",
     "(left _right : Nat) := left", "(_left right : Nat) := right", "keepStart 1 3 = 1"),
    ("Full", "self.count == MAX_TREE_LEAVES", "self.count != MAX_TREE_LEAVES",
     "decide (n = capacity)", "decide (n ≠ capacity)", "full 4294967296 = true"),
    ("Direction", "level & 1 == 1", "level & 1 != 1",
     "&&& 1) = 1", "&&& 1) ≠ 1", "fromLeft 13 2 = true"),
    ("Mask", "edge.count & width != 0", "edge.count & width == 0",
     "l)) ≠ 0", "l)) = 0", "occupied 4294967296 32 = true"),
    ("Marker", "u64::from(position) < start", "u64::from(position) <= start",
     "position < start", "position ≤ start", "marked 8 8 = 0"),
    ("Reset", "slot.first = 0", "slot.first = 1",
     "resetStart : Nat := 0", "resetStart : Nat := 1", "resetStart = 0"),
    ("HighSlot", "TREE_DEPTH + 1", "TREE_DEPTH + 2",
     "steps := depth + 1", "steps := depth + 2", "steps = 33"),
    ("Position", "u64::from(position) >= edge.count", "u64::from(position) > edge.count",
     "if p ≥ n", "if p > n", "resumeGate false 1 1 false true = 2"),
    ("Empty", "leaf == edge.zeros[0]", "leaf != edge.zeros[0]",
     "if empty then", "if !empty then", "resumeGate false 0 1 true false = 3"),
    ("Match", "&path) != root", "&path) == root",
     "if !matchesRoot", "if matchesRoot", "resumeGate false 0 1 false false = 4"),
    ("Next", "self.count < MAX_TREE_LEAVES", "self.count <= MAX_TREE_LEAVES",
     "decide (n < capacity)", "decide (n ≤ capacity)", "canAppend 4294967296 false = false"),
    ("Stop", "self.count() >= MAX_TREE_LEAVES", "self.count() > MAX_TREE_LEAVES",
     "if n ≥ capacity", "if n > capacity", "pushGate 4294967296 0 true = 1"),
    ("Order", "position != next", "position == next",
     "if p ≠ n", "if p = n", "pushGate 1 2 false = 3"),
    ("Pick", "track && !self.0.openings", "track || !self.0.openings",
     "track && busy", "track || busy", "replace false true = false"),
)
COMPILED = {"LeftCut", "RightCut", "Keep"}
RESIDUAL = (
    ("Count", "        self.count\n", "        self.count + 1\n"),
    ("Kind", "Self(Paths::new(Tree::Coin))", "Self(Paths::new(Tree::Data))"),
)
FALSE_CLAIMS = (
    ("WarmDrops", "(read fixed [] depth (fixture [(201,true)])).2.pending.length = 0",
     "losing a pending opening on a root read"),
    ("FrozenLive", "(takeOne fixed [] (fixture [(201,true)])).2.pending.length = 1",
     "retaining a live copy of a frozen opening"),
    ("TwoPicks", "(push fixed [] (fixture [(201,true)]) ⟨1,label 202,true⟩).2.pending.length = 2",
     "keeping both the previous and replacement selection"),
    ("WrongOrder", "(push fixed [] (fixture [(201,true)]) ⟨3,label 202,true⟩).2.count = 2",
     "advancing on a rejected append"),
    ("ResumeBusy", "(resume fixed [] (fixture [(201,true)]) 1 (label 20) (fun _ => label 0)).1 = 2",
     "checking the position before the selected-path guard"),
    ("WrongSide", "(scan 13 8)[2]? = some 1", "placing the first leaf of a subtree to its left"),
    ("Wrap", "(lastSiblings[31]?) = some 0", "dropping the high sibling on the last append"),
)

import FrontStep

namespace Ghost.Opening.Frontier

-- The observation law treats the digest library as an opaque writer.
-- Writing adjacent slices has the same effect as writing their
-- concatenation. Empty writes leave the context unchanged.
structure Writer (S : Type) where
  start : S
  write : S → List Nat → S
  finish : S → Digest
  nil : ∀ s, write s [] = s
  split : ∀ s xs ys, write (write s xs) ys = write s (xs ++ ys)

variable {S : Type} (w : Writer S)

def Writer.observe (ctx : Writer S) (bytes : List Nat) : Digest :=
  ctx.finish (ctx.write ctx.start bytes)

def tagPrefix (tag : List Nat) := (tag.length % 256) :: tag

-- First write the one-byte length, then the tag, then each input.
def streamed (tag : List Nat) (inputs : List (List Nat)) :=
  w.finish (inputs.foldl w.write
    (w.write (w.write w.start [tag.length % 256]) tag))

theorem feedAll (s : S) (chunks : List (List Nat)) :
    chunks.foldl w.write s = w.write s chunks.flatten := by
  induction chunks generalizing s with
  | nil => exact (w.nil s).symm
  | cons piece rest ih =>
    rw [List.foldl_cons, ih, w.split, List.flatten_cons]

theorem taggedBytes (tag : List Nat) (inputs : List (List Nat)) :
    streamed w tag inputs = w.observe (tagPrefix tag ++ inputs.flatten) := by
  rw [streamed, feedAll, w.split, w.split]
  rfl

-- Previously the prefix was a single slice prepended to a new array.
theorem sameTagInput (tag : List Nat) (inputs : List (List Nat)) :
    streamed w tag inputs =
      w.finish ((tagPrefix tag :: inputs).foldl w.write w.start) := by
  rw [taggedBytes, feedAll, List.flatten_cons]
  rfl

theorem splitInput (tag a b : List Nat) (before after : List (List Nat)) :
    streamed w tag (before ++ [a,b] ++ after) =
      streamed w tag (before ++ [a ++ b] ++ after) := by
  simp [taggedBytes]

theorem emptyTagPrefix : tagPrefix nodeEmpty.tail = nodeEmpty := by decide
theorem coinTagPrefix : tagPrefix nodeCoinTree.tail = nodeCoinTree := by decide
theorem dataTagPrefix : tagPrefix nodeDataTree.tail = nodeDataTree := by decide

theorem emptyDigest (domain : List Nat) :
    streamed w nodeEmpty.tail [] = zero w.observe domain 0 := by
  rw [taggedBytes, emptyTagPrefix, zero, List.flatten_nil, List.append_nil]

theorem parentDigest {tag : List Nat} (domain : tag = nodeCoinTree ∨ tag = nodeDataTree)
    {l : Nat} (level : l < 32) (a b : Digest) :
    streamed w tag.tail [[l % 256], digestList a, digestList b] =
      join w.observe tag l a b := by
  have exactTag : tagPrefix tag.tail = tag := by
    rcases domain with rfl | rfl
    · exact coinTagPrefix
    · exact dataTagPrefix
  rw [taggedBytes, exactTag, Nat.mod_eq_of_lt (show l < 256 by omega)]
  simp [join]

end Ghost.Opening.Frontier

#print axioms Ghost.Opening.Frontier.feedAll
#print axioms Ghost.Opening.Frontier.taggedBytes
#print axioms Ghost.Opening.Frontier.sameTagInput
#print axioms Ghost.Opening.Frontier.splitInput
#print axioms Ghost.Opening.Frontier.emptyTagPrefix
#print axioms Ghost.Opening.Frontier.coinTagPrefix
#print axioms Ghost.Opening.Frontier.dataTagPrefix
#print axioms Ghost.Opening.Frontier.emptyDigest
#print axioms Ghost.Opening.Frontier.parentDigest

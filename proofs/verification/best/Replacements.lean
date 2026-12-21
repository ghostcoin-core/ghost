import ObservedBranch

namespace Ghost.Best

def offset (i : Id) : Nat := ([0, 1, 2, 3, 4, 5, 6, 3, 7, 8, 9, 10, 11][i]?).getD 0
def previous (i : Id) : Nat := ([0, 0, 1, 2, 3, 4, 5, 2, 6, 8, 9, 10, 11][i]?).getD 0
def total (i : Id) : Nat := ([0, 8, 16, 17, 18, 19, 20, 24, 21, 22, 23, 24, 25][i]?).getD 0

def store (n : Nat) : Store :=
  ⟨0,n,fun x => n + offset x,previous,fun x => n + 1 + total x⟩

def replay : List Observation := [
  ⟨[0], [0], 1, [0, 1], .append, 8,
    [some 2, some 1]⟩,
  ⟨[0, 1], [0, 1], 2, [0, 1, 2], .append, 8,
    [some 3, some 2, some 1]⟩,
  ⟨[0, 1, 2], [0, 1, 2], 3, [0, 1, 2, 3], .append, 1,
    [some 4, some 3, some 2, some 1]⟩,
  ⟨[0, 1, 2, 3], [0, 1, 2, 3], 4, [0, 1, 2, 3, 4], .append, 1,
    [some 5, some 4, some 3, some 2, some 1]⟩,
  ⟨[0, 1, 2, 3, 4], [0, 1, 2, 3, 4], 5, [0, 1, 2, 3, 4, 5], .append, 1,
    [some 6, some 5, some 4, some 3, some 2, some 1]⟩,
  ⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 6, [0, 1, 2, 3, 4, 5, 6], .append, 1,
    [some 7, some 6, some 5, some 4, some 3, some 2, some 1]⟩,
  ⟨[0, 1, 2, 3, 4, 5, 6], [0, 1, 2], 7, [0, 1, 2, 7], .replace 4 1, 8,
    [some 4, some 3, some 2, none, none, none, none, some 1]⟩,
  ⟨[0, 1, 2, 7], [0, 1, 2, 3, 4, 5, 6], 8, [0, 1, 2, 7], .side, 1,
    [some 4, some 3, some 2, none, none, none, none, some 1, none]⟩,
  ⟨[0, 1, 2, 7], [0, 1, 2, 3, 4, 5, 6, 8], 9, [0, 1, 2, 7], .side, 1,
    [some 4, some 3, some 2, none, none, none, none, some 1, none, none]⟩,
  ⟨[0, 1, 2, 7], [0, 1, 2, 3, 4, 5, 6, 8, 9], 10, [0, 1, 2, 7], .side, 1,
    [some 4, some 3, some 2, none, none, none, none, some 1, none, none, none]⟩,
  ⟨[0, 1, 2, 7], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10], 11, [0, 1, 2, 7], .side, 1,
    [some 4, some 3, some 2, none, none, none, none, some 1, none, none, none, none]⟩,
  ⟨[0, 1, 2, 7], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11], 12, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12], .replace 1 9, 1,
    [some 12, some 11, some 10, some 9, some 8, some 7, some 6, none, some 5, some 4, some 3, some 2, some 1]⟩]

end Ghost.Best

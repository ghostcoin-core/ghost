-- Generated from the pinned node's ghostpriv package tests.
namespace Ghost.FfiBounds

def goObservedSizes : List (Nat × Nat) := [
  (1, 1638400),
  (2, 1411072),
  (3, 1638987),
  (4, 1638986),
  (5, 1638747),
  (6, 1638746),
  (7, 1638747),
  (8, 1639131),
  (9, 1412221),
  (10, 1411169),
  (11, 124),
  (12, 11),
  (13, 655),
  (14, 84)]

def nocgoRows : List (Nat × Bool) := [
  (1, true),
  (2, true),
  (3, true),
  (4, true),
  (5, true),
  (6, true),
  (7, true),
  (8, true),
  (9, true),
  (10, true),
  (11, true),
  (12, true),
  (13, true)]

def preimageRows : List (Nat × Bool × Bool × Bool × Nat × Nat) := [
  (1, true, true, true, 0, 0),
  (2, false, true, true, 0, 1),
  (3, false, true, true, 0, 1),
  (4, false, true, true, 0, 1),
  (5, true, false, true, 0, 2),
  (6, true, false, true, 0, 2),
  (7, true, true, false, 0, 4),
  (8, true, true, false, 0, 4),
  (9, true, true, false, 1, 4),
  (10, true, true, true, 1, 3),
  (11, true, true, true, 2, 4),
  (12, true, true, true, 3, 5),
  (13, true, true, true, 4, 5),
  (14, true, true, true, 5, 6),
  (15, true, true, true, 6, 6),
  (16, true, true, true, 7, 6),
  (17, true, true, true, 8, 6)]

def envelopeRows : List (Nat × Nat × Bool) := [
  (1, 1638986, false),
  (1, 1638987, true),
  (1, 1638988, false),
  (2, 1638746, false),
  (2, 1638747, true),
  (2, 1638748, false),
  (3, 1639130, false),
  (3, 1639131, true),
  (3, 1639132, false),
  (4, 1412220, false),
  (4, 1412221, true),
  (4, 1412222, false),
  (5, 1411168, false),
  (5, 1411169, true),
  (5, 1411170, false),
  (6, 1638746, false),
  (6, 1638747, true),
  (6, 1638748, false),
  (7, 1638998, false),
  (7, 1638999, true),
  (7, 1639000, false),
  (8, 1638496, false),
  (8, 1638497, true),
  (8, 1638498, false)]

end Ghost.FfiBounds

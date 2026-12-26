import TotalBytes

namespace Ghost.TotalWords

def set32 (b : StorageWord) : Counter :=
  ⟨uint64 b.fourth, uint64 b.third, uint64 b.second, uint64 b.first⟩

def bytes32 (x : Counter) : StorageWord :=
  ⟨bigEndian x.d, bigEndian x.c, bigEndian x.b, bigEndian x.a⟩

def slot (i : Limb) : StorageWord :=
  ⟨blank, blank, blank, bigEndian i⟩

def addOverflow (x y : Counter) : Counter × Flag :=
  let a := plus64 x.a y.a 0
  let b := plus64 x.b y.b a.2
  let c := plus64 x.c y.c b.2
  let d := plus64 x.d y.d c.2
  (⟨a.1, b.1, c.1, d.1⟩, d.2)

def sub (x y : Counter) : Counter :=
  let a := minus64 x.a y.a 0
  let b := minus64 x.b y.b a.2
  let c := minus64 x.c y.c b.2
  let d := minus64 x.d y.d c.2
  ⟨a.1, b.1, c.1, d.1⟩

def ltFlag (x y : Counter) : Flag :=
  let a := minus64 x.a y.a 0
  let b := minus64 x.b y.b a.2
  let c := minus64 x.c y.c b.2
  let d := minus64 x.d y.d c.2
  d.2

def gtFlag (x y : Counter) : Flag := ltFlag y x

def totalIn : Limb := 0
def totalOut : Limb := 1
def totalEscrow : Limb := 2

end Ghost.TotalWords

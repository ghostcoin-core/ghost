namespace Ghost.Witness

def chainId : Nat := 6777972
def blockTime : Nat := 30
def drift : Nat := 30
def window : Nat := 1024
def maxAge : Nat := 600
def multiplier : Nat := 4
def lead : Nat := 2
def attemptsAfterFirst : Nat := 2
def origins : Nat := 2
def sources : Nat := 2
def display : Nat := 1
def depth : Nat := 2
def epoch : Nat := 8192
def lag : Nat := 256

def sampleStart : Nat := 100000
def sampleDifficulty : Nat := 16385
def priorWork : Nat := 79228162514264337593543950343
def timeCases : List (Nat × Nat × Nat × Bool) :=
  [(99969,99999,1,false),
   (99970,100000,1,true),
   (99971,100001,0,false),
   (100000,100000,0,false),
   (100001,100001,1,true),
   (100029,100029,1,true),
   (100030,100030,1,true),
   (100059,100059,1,true),
   (100060,100060,4096,false),
   (100060,100060,4097,true),
   (100090,100090,8192,false),
   (100090,100090,8193,true),
   (103600,102999,1000000,false),
   (103600,103000,1000000,true),
   (103600,103631,1000000,false),
   (103600,103630,1000000,true),
   (130720,130720,4190463,false),
   (130720,130720,4190464,true),
   (130720,130720,9000000,true),
   (130721,130721,9000000,false)]

def keyCases : List (Nat × List Nat) :=
  [(1,[0]),
   (8192,[0]),
   (8193,[0,8192]),
   (8448,[0,8192]),
   (8449,[0,8192]),
   (16384,[0,8192]),
   (16385,[0,8192,16384]),
   (16640,[0,8192,16384]),
   (16641,[0,8192,16384]),
   (5256000,[0,5242880,5251072]),
   (4294967629,[0,4294959104,4294967296]),
   (9007199254740991,[0,9007199254724608,9007199254732800])]

end Ghost.Witness

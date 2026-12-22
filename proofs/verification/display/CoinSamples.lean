import CoinStream
open Ghost.Display
def start : CoinHeader := ⟨11,10,0,(3,4,5),0⟩
def paid : CoinHeader := ⟨12,11,1,(6,7,5),1⟩
def spent : CoinHeader := ⟨13,12,2,(8,9,10),2⟩
def original : CoinEvent := ⟨⟨0,0,[1],[2],some [3]⟩,none⟩
def remainder : CoinEvent := ⟨⟨0,1,[4],[5],some [6]⟩,some 17⟩
def view : CoinEvidence :=
  ⟨(fun k => if k = 13 then spent else if k = 12 then paid else start),
   (fun r => if r = 1 then [original] else if r = 2 then [remainder] else []),
   (3,4,5), (fun xs => if xs = [original,remainder] then 10 else 5)⟩
def history (h : CoinHeader) : List CoinEvent :=
  if h = spent then [original,remainder] else if h = paid then [original] else []
example : ValidCoins view (fun h => h = start ∨ h = paid ∨ h = spent) history := by
  constructor <;> intro h member <;> rcases member with rfl | rfl | rfl <;> decide
example : restoreCoins view start [paid,spent] = some (spent,[original,remainder]) := by decide
example : earlierCoins view spent [[paid],[start]] = some start := by decide
example : earlierCoins view spent [[paid,start]] = some start := by decide

def atSlot (tree pos : Nat) : CoinEvent :=
  {original with appended := {original.appended with tree, position := pos}}
def last : CoinEvent := atSlot 0 (2^32-1)
def nextTree : CoinEvent := atSlot 1 0
def code (xs : List CoinHeader) : Nat :=
  if xs = [start,paid] then 1 else if xs = [spent] then 2 else 3

example : readBlocks ⟨0,2^32-1⟩ [[last],[],[]] = some ⟨0,2^32⟩ := by decide
example : readBlocks ⟨0,2^32-1⟩ [[last],[],[nextTree]] = some ⟨1,1⟩ := by decide
example : readBlocks ⟨255,2^32-2⟩ [[atSlot 255 (2^32-2)]] = some ⟨255,2^32-1⟩ := by decide
example : consumeFrames code [1,2] [[start,paid]] = some [2] := by decide
example : consumeFrames code [2] [[spent]] = some [] := by decide

def earlier : MatchRow := ⟨7,false,true⟩
def newest : MatchRow := ⟨19,false,true⟩
def paidOut : MatchRow := ⟨29,true,true⟩
def waiting : MatchRow := ⟨30,false,false⟩
def selectedPath (pages : List (List MatchRow)) := pages.foldl updatePath none

example : selectedPath [[earlier],[],[newest,paidOut],[]] = some 19 := by decide
example : selectedPath [[earlier,newest],[paidOut,waiting]] = none := by decide
example : selectedPath [[paidOut]] = none := by decide

import CallbackTrials

namespace Ghost.HistoryCallback

def trials : List Trial := [
  ⟨none,⟨1021,some [⟨[1],1,[⟨1,[1],List.replicate 468 0⟩,⟨2,[4],List.replicate 420 0⟩]⟩]⟩,⟨.missing,1⟩⟩,
  ⟨none,⟨1021,some [⟨[1],1,[⟨1,[1],List.replicate 468 0⟩,⟨2,[4],List.replicate 420 0⟩]⟩]⟩,⟨.missing,1⟩⟩,
  ⟨some 0,⟨540,some [⟨[2],6,[⟨1,[1],List.replicate 468 0⟩]⟩]⟩,⟨.logs [],1⟩⟩,
  ⟨some 1,⟨0,none⟩,⟨.wrong 0 1,2⟩⟩,
  ⟨some 2,⟨1,some []⟩,⟨.wrong 0 2,2⟩⟩,
  ⟨some 2,⟨626,some [⟨[1],5,[⟨0,[],List.replicate 0 0⟩,⟨1,[2,0],List.replicate 472 0⟩,⟨2,[],List.replicate 0 0⟩]⟩]⟩,⟨.wrong 1 2,2⟩⟩,
  ⟨some 1,⟨1346,some [⟨[1],5,[⟨0,[],List.replicate 0 0⟩,⟨1,[2,0],List.replicate 472 0⟩,⟨2,[],List.replicate 0 0⟩]⟩,⟨[4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],9,[⟨1,[2,0],List.replicate 472 0⟩,⟨2,[5,0],List.replicate 21 0⟩]⟩]⟩,⟨.wrong 2 1,2⟩⟩,
  ⟨some 1,⟨5,some [⟨[],2,[]⟩]⟩,⟨.logs [],2⟩⟩,
  ⟨some 1,⟨1021,some [⟨[1],1,[⟨1,[1],List.replicate 468 0⟩,⟨2,[4],List.replicate 420 0⟩]⟩]⟩,⟨.logs [.coin,.data],2⟩⟩,
  ⟨some 1,⟨723,some [⟨[4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],9,[⟨1,[2,0],List.replicate 472 0⟩,⟨2,[5,0],List.replicate 21 0⟩]⟩]⟩,⟨.logs [.coin,.coinMarkers,.dataMarkers],2⟩⟩,
  ⟨some 3,⟨1745,some [⟨[1],1,[⟨1,[1],List.replicate 468 0⟩,⟨2,[4],List.replicate 420 0⟩]⟩,⟨[],2,[]⟩,⟨[4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],9,[⟨1,[2,0],List.replicate 472 0⟩,⟨2,[5,0],List.replicate 21 0⟩]⟩]⟩,⟨.logs [.coin,.data,.coin,.coinMarkers,.dataMarkers],2⟩⟩,
  ⟨some 2,⟨1644,some [⟨[1],1,[⟨1,[1],List.replicate 468 0⟩,⟨2,[4],List.replicate 420 0⟩]⟩,⟨[1],5,[⟨0,[],List.replicate 0 0⟩,⟨1,[2,0],List.replicate 472 0⟩,⟨2,[],List.replicate 0 0⟩]⟩]⟩,⟨.invalid ⟨1,some 2⟩,2⟩⟩,
  ⟨some 2,⟨1163,some [⟨[1],5,[⟨0,[],List.replicate 0 0⟩,⟨1,[2,0],List.replicate 472 0⟩,⟨2,[],List.replicate 0 0⟩]⟩,⟨[2],6,[⟨1,[1],List.replicate 468 0⟩]⟩]⟩,⟨.wrong 0 2,2⟩⟩,
  ⟨some 2,⟨1163,some [⟨[2],6,[⟨1,[1],List.replicate 468 0⟩]⟩,⟨[1],5,[⟨0,[],List.replicate 0 0⟩,⟨1,[2,0],List.replicate 472 0⟩,⟨2,[],List.replicate 0 0⟩]⟩]⟩,⟨.wrong 0 2,2⟩⟩
]

end Ghost.HistoryCallback

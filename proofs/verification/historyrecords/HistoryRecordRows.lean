import HistoryRecordTrials

namespace Ghost.HistoryRecords

def trials : List Trial := [
  ⟨[],⟨.ok [],[]⟩⟩,
  ⟨[some []],⟨.ok [],[0]⟩⟩,
  ⟨[some [some ⟨.other,.other,0,0⟩,some ⟨.other,.other,0,0⟩],some [some ⟨.other,.other,0,0⟩]],⟨.ok [],[0,0,0]⟩⟩,
  ⟨[some [some ⟨.coin,.commit,1,468⟩]],⟨.ok [⟨0,0,.coin,380,true⟩],[1]⟩⟩,
  ⟨[some [some ⟨.coin,.commit,1,468⟩,some ⟨.coin,.commit,1,452⟩,some ⟨.coin,.commit,1,244⟩,some ⟨.coin,.reveal,2,472⟩,some ⟨.coin,.reveal,2,248⟩,some ⟨.coin,.policy,2,504⟩,some ⟨.data,.dataCommit,1,436⟩,some ⟨.data,.dataCommit,1,420⟩,some ⟨.data,.dataReveal,2,21⟩]],⟨.ok [⟨0,0,.coin,380,true⟩,⟨0,1,.coin,380,false⟩,⟨0,2,.coin,156,true⟩,⟨0,3,.coin,380,false⟩,⟨0,3,.coinMarkers,0,false⟩,⟨0,4,.coin,156,false⟩,⟨0,4,.coinMarkers,0,false⟩,⟨0,5,.coin,380,false⟩,⟨0,5,.coinMarkers,0,false⟩,⟨0,6,.data,380,true⟩,⟨0,7,.data,380,false⟩,⟨0,8,.dataMarkers,0,false⟩],[12,11,10,9,7,5,3,2,1]⟩⟩,
  ⟨[some [some ⟨.coin,.commit,1,244⟩,some ⟨.coin,.reveal,2,472⟩],some [some ⟨.other,.other,0,0⟩,some ⟨.other,.other,0,0⟩,some ⟨.coin,.reveal,2,248⟩],some [some ⟨.coin,.policy,2,504⟩,some ⟨.data,.dataCommit,1,420⟩],some [some ⟨.data,.dataReveal,2,21⟩]],⟨.ok [⟨0,0,.coin,156,true⟩,⟨0,1,.coin,380,false⟩,⟨0,1,.coinMarkers,0,false⟩,⟨1,2,.coin,156,false⟩,⟨1,2,.coinMarkers,0,false⟩,⟨2,0,.coin,380,false⟩,⟨2,0,.coinMarkers,0,false⟩,⟨2,1,.data,380,false⟩,⟨3,0,.dataMarkers,0,false⟩],[9,8,0,0,6,4,2,1]⟩⟩,
  ⟨[some [],some [some ⟨.other,.other,0,0⟩,some ⟨.coin,.commit,1,468⟩],some [],some [some ⟨.coin,.reveal,2,472⟩,some ⟨.data,.dataCommit,1,436⟩,some ⟨.data,.dataReveal,2,21⟩],some []],⟨.ok [⟨1,1,.coin,380,true⟩,⟨3,0,.coin,380,false⟩,⟨3,0,.coinMarkers,0,false⟩,⟨3,1,.data,380,true⟩,⟨3,2,.dataMarkers,0,false⟩],[0,0,1,0,4,2,1,0]⟩⟩,
  ⟨[some [some ⟨.coin,.commit,1,468⟩,some ⟨.other,.other,0,0⟩,some ⟨.other,.other,0,0⟩,some ⟨.data,.dataCommit,1,436⟩,some ⟨.data,.dataCommit,1,420⟩]],⟨.ok [⟨0,0,.coin,380,true⟩,⟨0,3,.data,380,true⟩,⟨0,4,.data,380,false⟩],[1,0,0,2,1]⟩⟩,
  ⟨[some [some ⟨.coin,.reveal,2,472⟩,some ⟨.other,.other,0,0⟩,some ⟨.other,.other,0,0⟩,some ⟨.data,.dataReveal,2,21⟩,some ⟨.other,.other,0,0⟩,some ⟨.other,.other,0,0⟩],some [some ⟨.coin,.commit,1,468⟩]],⟨.ok [⟨0,0,.coin,380,false⟩,⟨0,0,.coinMarkers,0,false⟩,⟨0,3,.dataMarkers,0,false⟩,⟨1,0,.coin,380,true⟩],[3,0,0,1,0,0,1]⟩⟩,
  ⟨[some [some ⟨.data,.dataCommit,1,436⟩,some ⟨.coin,.commit,1,468⟩,some ⟨.data,.dataCommit,1,436⟩,some ⟨.coin,.commit,1,244⟩],some [some ⟨.data,.dataCommit,1,436⟩,some ⟨.coin,.commit,1,244⟩,some ⟨.coin,.commit,1,468⟩,some ⟨.data,.dataCommit,1,436⟩]],⟨.ok [⟨0,0,.data,380,true⟩,⟨0,1,.coin,380,true⟩,⟨0,2,.data,380,true⟩,⟨0,3,.coin,156,true⟩,⟨1,0,.data,380,true⟩,⟨1,1,.coin,156,true⟩,⟨1,2,.coin,380,true⟩,⟨1,3,.data,380,true⟩],[8,7,6,5,4,3,2,1]⟩⟩,
  ⟨[none,some [some ⟨.coin,.commit,1,468⟩]],⟨.failed ⟨0,none⟩,[0,1]⟩⟩,
  ⟨[some [some ⟨.coin,.commit,1,468⟩,some ⟨.coin,.reveal,2,472⟩],some [],none,some [some ⟨.coin,.other,0,468⟩]],⟨.failed ⟨2,none⟩,[3,2,0,0,1]⟩⟩,
  ⟨[some [none,some ⟨.coin,.commit,1,468⟩]],⟨.failed ⟨0,some 0⟩,[0,1]⟩⟩,
  ⟨[some [some ⟨.coin,.commit,1,468⟩],some [some ⟨.other,.other,0,0⟩,some ⟨.coin,.reveal,2,472⟩,none,some ⟨.coin,.other,0,468⟩],none],⟨.failed ⟨1,some 2⟩,[3,0,2,0,1,0]⟩⟩,
  ⟨[some [some ⟨.coin,.commit,1,468⟩],some [some ⟨.other,.other,0,0⟩,some ⟨.data,.dataCommit,1,435⟩],none],⟨.failed ⟨1,some 1⟩,[2,0,1,0]⟩⟩,
  ⟨[some [some ⟨.coin,.other,0,468⟩,some ⟨.coin,.commit,1,452⟩]],⟨.failed ⟨0,some 0⟩,[2,1]⟩⟩,
  ⟨[some [some ⟨.coin,.commit,1,468⟩,some ⟨.data,.other,2,21⟩],some [none]],⟨.failed ⟨0,some 1⟩,[2,1,0]⟩⟩,
  ⟨[some [some ⟨.other,.other,0,0⟩,some ⟨.data,.dataReveal,2,21⟩],some [some ⟨.coin,.commit,2,244⟩,some ⟨.coin,.commit,1,468⟩]],⟨.failed ⟨1,some 0⟩,[0,4,3,1]⟩⟩
]

end Ghost.HistoryRecords

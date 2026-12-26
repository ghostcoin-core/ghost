import FrozenTrials

namespace Ghost.FrozenRange

def rawArchive : Fixture :=
  ⟨true,6,0,0,[⟨0,0⟩,⟨0,0⟩,⟨0,3⟩,⟨0,7⟩,⟨0,7⟩,⟨1,5⟩,⟨1,7⟩],
    [[1,2,3,4,5,6,7],[8,9,10,11,12,13,14]],
    []⟩

theorem observed01 : observe rawArchive ⟨0,10,0,.normal⟩ =
  ⟨.ok ([0,3,4,0,5,2],[1,2,3,4,5,6,7,8,9,10,11,12,13,14]),
   .ok [[],[1,2,3],[4,5,6,7],[],[8,9,10,11,12],[13,14]],[0,3,4,0,5,2]⟩ := by decide

theorem observed02 : observe rawArchive ⟨0,2,1,.normal⟩ =
  ⟨.ok ([0],[]),
   .ok [[]],[0]⟩ := by decide

theorem observed03 : observe rawArchive ⟨1,2,7,.normal⟩ =
  ⟨.ok ([3,4],[1,2,3,4,5,6,7]),
   .ok [[1,2,3],[4,5,6,7]],[3,4]⟩ := by decide

theorem observed04 : observe rawArchive ⟨1,2,6,.normal⟩ =
  ⟨.ok ([3],[1,2,3]),
   .ok [[1,2,3]],[3]⟩ := by decide

theorem observed05 : observe rawArchive ⟨2,6,1,.normal⟩ =
  ⟨.ok ([4],[4,5,6,7]),
   .ok [[4,5,6,7]],[4]⟩ := by decide

theorem observed06 : observe rawArchive ⟨3,2,1,.normal⟩ =
  ⟨.ok ([0],[]),
   .ok [[]],[0]⟩ := by decide

theorem observed07 : observe rawArchive ⟨3,1,1,.normal⟩ =
  ⟨.ok ([0],[]),
   .ok [[]],[0]⟩ := by decide

theorem observed08 : observe rawArchive ⟨4,18446744073709551615,18446744073709551615,.normal⟩ =
  ⟨.ok ([5,2],[8,9,10,11,12,13,14]),
   .ok [[8,9,10,11,12],[13,14]],[5,2]⟩ := by decide

theorem observed09 : observe rawArchive ⟨5,1,2097152,.normal⟩ =
  ⟨.ok ([2],[13,14]),
   .ok [[13,14]],[2]⟩ := by decide

theorem observed10 : observe rawArchive ⟨6,1,0,.normal⟩ =
  ⟨.failed .outside,
   .failed .outside,[]⟩ := by decide

theorem observed11 : observe rawArchive ⟨2,0,0,.normal⟩ =
  ⟨.failed .outside,
   .failed .outside,[]⟩ := by decide

theorem observed12 : observe rawArchive ⟨0,1,0,.missing 0⟩ =
  ⟨.failed (.missing 0),
   .failed (.missing 0),[]⟩ := by decide

theorem observed13 : observe rawArchive ⟨0,2,1,.missing 0⟩ =
  ⟨.ok ([0],[]),
   .ok [[]],[0]⟩ := by decide

theorem observed14 : observe rawArchive ⟨0,8,0,.missing 1⟩ =
  ⟨.failed (.missing 1),
   .failed (.missing 1),[]⟩ := by decide

theorem observed15 : observe rawArchive ⟨1,8,0,.short 1⟩ =
  ⟨.failed (.read 1 0 7 1),
   .failed (.read 1 0 7 1),[]⟩ := by decide

def removedFile : Fixture :=
  ⟨true,6,4,4,[⟨1,4⟩,⟨1,5⟩,⟨1,7⟩],
    [[],[8,9,10,11,12,13,14]],
    []⟩

theorem observed16 : observe removedFile ⟨3,2,0,.normal⟩ =
  ⟨.failed .outside,
   .failed .outside,[]⟩ := by decide

theorem observed17 : observe removedFile ⟨4,8,0,.normal⟩ =
  ⟨.ok ([5,2],[8,9,10,11,12,13,14]),
   .ok [[8,9,10,11,12],[13,14]],[5,2]⟩ := by decide

def hiddenEntry : Fixture :=
  ⟨true,6,5,4,[⟨1,4⟩,⟨1,5⟩,⟨1,7⟩],
    [[],[8,9,10,11,12,13,14]],
    []⟩

theorem observed18 : observe hiddenEntry ⟨4,8,0,.normal⟩ =
  ⟨.failed .outside,
   .failed .outside,[]⟩ := by decide

theorem observed19 : observe hiddenEntry ⟨5,8,0,.normal⟩ =
  ⟨.ok ([2],[13,14]),
   .ok [[13,14]],[2]⟩ := by decide

theorem observed20 : observe hiddenEntry ⟨0,0,0,.closed⟩ =
  ⟨.failed .closed,
   .failed .closed,[]⟩ := by decide

def packedArchive : Fixture :=
  ⟨false,5,0,0,[⟨0,0⟩,⟨0,6⟩,⟨0,12⟩,⟨1,5⟩,⟨1,6⟩,⟨1,12⟩],
    [[24,0,3,90,1,0,26,0,7,98,1,0],[3,8,9,10,11,0,4,12,21,22,23,24]],
    [([24,0,3,90,1,0],[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]),([26,0,7,98,1,0],[7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7]),([3,8,9,10,11],[9,10,11]),([0],[]),([4,12,21,22,23,24],[21,22,23,24])]⟩

theorem observed21 : observe packedArchive ⟨0,10,0,.normal⟩ =
  ⟨.ok ([6,6,5,1,6],[24,0,3,90,1,0,26,0,7,98,1,0,3,8,9,10,11,0,4,12,21,22,23,24]),
   .ok [[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],[7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],[9,10,11],[],[21,22,23,24]],[]⟩ := by decide

theorem observed22 : observe packedArchive ⟨0,2,1,.normal⟩ =
  ⟨.ok ([6],[24,0,3,90,1,0]),
   .ok [[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]],[]⟩ := by decide

theorem observed23 : observe packedArchive ⟨0,2,40,.normal⟩ =
  ⟨.ok ([6,6],[24,0,3,90,1,0,26,0,7,98,1,0]),
   .ok [[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]],[]⟩ := by decide

theorem observed24 : observe packedArchive ⟨0,2,50,.normal⟩ =
  ⟨.ok ([6,6],[24,0,3,90,1,0,26,0,7,98,1,0]),
   .ok [[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],[7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7]],[]⟩ := by decide

theorem observed25 : observe packedArchive ⟨2,2,5,.normal⟩ =
  ⟨.ok ([5],[3,8,9,10,11]),
   .ok [[9,10,11]],[]⟩ := by decide

theorem observed26 : observe packedArchive ⟨0,8,0,.missing 1⟩ =
  ⟨.failed (.missing 1),
   .failed (.missing 1),[]⟩ := by decide

theorem observed27 : observe packedArchive ⟨1,8,0,.short 1⟩ =
  ⟨.failed (.read 1 0 12 1),
   .failed (.read 1 0 12 1),[]⟩ := by decide

theorem observed28 : observe packedArchive ⟨0,0,0,.closed⟩ =
  ⟨.failed .closed,
   .failed .closed,[]⟩ := by decide

end Ghost.FrozenRange

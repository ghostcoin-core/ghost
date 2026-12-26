import PageBucketRows

namespace Ghost.SnapshotPages

theorem bucketTrialCoverage :
    bucketTrials.length = 18 ∧
    bucketTrials.map (fun t => t.observed.status) =
      List.replicate 11 .success ++ [.failure,.short,.wrong,.missing,.closed,.success,.success] ∧
    bucketTrials.map (fun t => t.observed.more) =
      [false,false,true,true,false,false,false,true,true,true,true,false,false,false,false,false,false,true] := by
  decide +kernel

theorem bucketDifferential :
    bucketTrials.map trialResult = bucketTrials.map BucketTrial.observed := by
  decide +kernel

#print axioms bucketTrialCoverage
#print axioms bucketDifferential

end Ghost.SnapshotPages

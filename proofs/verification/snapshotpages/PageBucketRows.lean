import PageBucketTrials

namespace Ghost.SnapshotPages

def bucketTrials : List BucketTrial := [
  ⟨[],0,0,0,16777215,.clean,0,
    ⟨[],.success,[],false,0⟩⟩,
  ⟨[8,6,5,4,3,13,11,12,10,9,2,1,8192],8192,8192,0,8388607,.clean,0,
    ⟨[],.success,[],false,0⟩⟩,
  ⟨[8,6,5,4,3,13,11,12,10,9,2,1,8192],8192,3,3,8388607,.clean,0,
    ⟨[.point 3,.point 4,.point 5],.success,[3,4,5],true,6⟩⟩,
  ⟨[8,6,5,4,3,13,11,12,10,9,2,1,8192],8192,3,8,8388607,.clean,0,
    ⟨[.advance 3,.advance 4,.advance 5,.advance 6,.advance 7,.advance 8,.advance 9,.advance 10,.advance 11,.release],.success,[3,4,5,6,8,9,10,11],true,12⟩⟩,
  ⟨[8,6,5,4,3,13,11,12,10,9,2,1,8192],8192,3,0,8388607,.wrapped,0,
    ⟨[.point 3,.point 4,.point 5,.point 6,.point 8,.point 9,.point 10,.point 11,.point 12,.point 13],.success,[3,4,5,6,8,9,10,11,12,13],false,0⟩⟩,
  ⟨[8,7,6,5,4,4,2,1],8192,0,0,8388607,.clean,0,
    ⟨[.advance 1,.advance 2,.advance 3,.advance 4,.release,.point 4,.point 5,.point 6,.point 7,.point 8],.success,[1,2,4,4,5,6,7,8],false,0⟩⟩,
  ⟨[8,7,6,5,4,3,200,1],8192,0,0,8388607,.clean,0,
    ⟨[.point 1,.point 3,.point 4,.point 5,.point 6,.point 7,.point 8,.point 200],.success,[1,3,4,5,6,7,8,200],false,0⟩⟩,
  ⟨[8,6,5,4,3,13,11,12,10,9,2,1,8192],8192,3,8,8388607,.gap,7,
    ⟨[.advance 3,.advance 4,.advance 5,.advance 6,.advance 7,.release,.point 8,.point 9,.point 10,.point 11],.success,[3,4,5,6,8,9,10,11],true,12⟩⟩,
  ⟨[8,6,5,4,3,13,11,12,10,9,2,1,8192],8192,3,8,8388607,.failure,7,
    ⟨[.advance 3,.advance 4,.advance 5,.advance 6,.advance 7,.release,.point 8,.point 9,.point 10,.point 11],.success,[3,4,5,6,8,9,10,11],true,12⟩⟩,
  ⟨[8,6,5,4,3,13,11,12,10,9,2,1,8192],8192,3,8,8388607,.short,7,
    ⟨[.advance 3,.advance 4,.advance 5,.advance 6,.advance 7,.advance 8,.advance 9,.advance 10,.advance 11,.release],.success,[3,4,5,6,8,9,10,11],true,12⟩⟩,
  ⟨[8,6,5,4,3,13,11,12,10,9,2,1,8192],8192,3,8,8388607,.gap,8,
    ⟨[.advance 3,.advance 4,.advance 5,.advance 6,.advance 7,.advance 8,.release,.point 8,.point 9,.point 10,.point 11],.success,[3,4,5,6,8,9,10,11],true,12⟩⟩,
  ⟨[8,6,5,4,3,13,11,12,10,9,2,1,8192],8192,3,8,8388607,.failure,8,
    ⟨[.advance 3,.advance 4,.advance 5,.advance 6,.advance 7,.advance 8,.release],.failure,[],false,0⟩⟩,
  ⟨[8,6,5,4,3,13,11,12,10,9,2,1,8192],8192,3,8,8388607,.short,8,
    ⟨[.advance 3,.advance 4,.advance 5,.advance 6,.advance 7,.advance 8,.release],.short,[],false,0⟩⟩,
  ⟨[8,6,5,4,3,13,11,12,10,9,2,1,8192],8192,3,8,8388607,.wrong,8,
    ⟨[.advance 3,.advance 4,.advance 5,.advance 6,.advance 7,.advance 8,.release],.wrong,[],false,0⟩⟩,
  ⟨[8,6,5,4,3,13,11,12,10,9,2,1,8192],8192,3,8,8388607,.missing,8,
    ⟨[.advance 3,.advance 4,.advance 5,.advance 6,.advance 7,.advance 8,.release,.point 8],.missing,[],false,0⟩⟩,
  ⟨[8,6,5,4,3,13,11,12,10,9,2,1,8192],8192,3,8,8388607,.closed,8,
    ⟨[],.closed,[],false,0⟩⟩,
  ⟨[4294967295,4294967288,4294967289,4294967290,4294967291,4294967292,4294967293,4294967294],4294967296,4294967288,8,15,.clean,0,
    ⟨[.advance 4294967288,.advance 4294967289,.advance 4294967290,.advance 4294967291,.advance 4294967292,.advance 4294967293,.advance 4294967294,.advance 4294967295,.release],.success,[4294967288,4294967289,4294967290,4294967291,4294967292,4294967293,4294967294,4294967295],false,0⟩⟩,
  ⟨[4294967295,4294967288,4294967289,4294967290,4294967291,4294967292,4294967293,4294967294,4294967295],4294967296,4294967288,8,15,.clean,0,
    ⟨[.advance 4294967288,.advance 4294967289,.advance 4294967290,.advance 4294967291,.advance 4294967292,.advance 4294967293,.advance 4294967294,.advance 4294967295,.release],.success,[4294967288,4294967289,4294967290,4294967291,4294967292,4294967293,4294967294,4294967295],true,0⟩⟩]

end Ghost.SnapshotPages

-- Generated with the compiled StateDB on both trie backends.
import AccountTrials

namespace Ghost.AccountJournal

def observed : List Trial := [
  -- repeated touches and equal snapshot indices
  ⟨[3,30,31],[],[
    (.save,⟨true,[(none,0),(none,0),(none,0)],0,none,0,[(0,0)],1⟩),
    (.write (.add 3 0),⟨true,[(some ⟨⟨0,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,3),(none,0),(none,0)],2,some (.touch 3),0,[(0,0)],1⟩),
    (.write (.add 3 0),⟨true,[(some ⟨⟨0,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,5),(none,0),(none,0)],3,some (.touch 3),0,[(0,0)],1⟩),
    (.save,⟨true,[(some ⟨⟨0,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,5),(none,0),(none,0)],3,some (.touch 3),0,[(0,0),(1,3)],2⟩),
    (.save,⟨true,[(some ⟨⟨0,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,5),(none,0),(none,0)],3,some (.touch 3),0,[(0,0),(1,3),(2,3)],3⟩),
    (.write (.add 30 0),⟨true,[(some ⟨⟨0,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,5),(some ⟨⟨0,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,2),(none,0)],5,some (.touch 30),0,[(0,0),(1,3),(2,3)],3⟩),
    (.write (.sub 31 0),⟨true,[(some ⟨⟨0,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,5),(some ⟨⟨0,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,2),(some ⟨⟨0,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,1)],6,some (.create 31),0,[(0,0),(1,3),(2,3)],3⟩),
    (.write (.add 3 0),⟨true,[(some ⟨⟨0,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,7),(some ⟨⟨0,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,2),(some ⟨⟨0,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,1)],7,some (.touch 3),0,[(0,0),(1,3),(2,3)],3⟩),
    (.restore 1,⟨true,[(some ⟨⟨0,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,6),(none,0),(none,0)],3,some (.touch 3),0,[(0,0)],3⟩),
    (.restore 2,⟨false,[(some ⟨⟨0,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,6),(none,0),(none,0)],3,some (.touch 3),0,[(0,0)],3⟩),
    (.restore 0,⟨true,[(none,3),(none,0),(none,0)],0,none,0,[],3⟩),
    (.save,⟨true,[(none,3),(none,0),(none,0)],0,none,0,[(3,0)],4⟩),
    (.finalise true,⟨true,[(none,3),(none,0),(none,0)],0,none,0,[],4⟩),
    (.restore 3,⟨false,[(none,3),(none,0),(none,0)],0,none,0,[],4⟩),
    (.write (.add 30 0),⟨true,[(none,3),(some ⟨⟨0,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,2),(none,0)],2,some (.touch 30),0,[],4⟩),
    (.finalise true,⟨true,[(none,0),(some ⟨⟨0,0,0,false,false,true,none⟩,some (none),⟨none,none,none,none⟩,true,true⟩,0),(none,0)],0,none,0,[],4⟩),
    (.save,⟨true,[(none,0),(some ⟨⟨0,0,0,false,false,true,none⟩,some (none),⟨none,none,none,none⟩,true,true⟩,0),(none,0)],0,none,0,[(4,0)],5⟩),
    (.write (.add 30 7),⟨true,[(none,0),(some ⟨⟨7,0,0,false,true,false,none⟩,some (none),⟨none,none,none,none⟩,true,true⟩,2),(none,0)],2,some (.balance 30 0),0,[(4,0)],5⟩),
    (.restore 4,⟨true,[(none,0),(some ⟨⟨0,0,0,false,false,true,none⟩,some (none),⟨none,none,none,none⟩,true,true⟩,0),(none,0)],0,none,0,[],5⟩)]⟩,
  -- live resets and origin caches
  ⟨[9,10],[(9,⟨⟨117,2,1,false,false,false,some 2⟩,none,⟨some 3,some 4,some (some 2),some 5⟩,false,true⟩),(10,⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩)],[
    (.save,⟨true,[(some ⟨⟨117,2,1,false,false,false,some 2⟩,none,⟨some 3,some 4,some (some 2),some 5⟩,false,true⟩,0),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],0,none,0,[(0,0)],1⟩),
    (.write (.restricted 9),⟨true,[(some ⟨⟨117,2,1,false,false,false,some 2⟩,none,⟨some 3,some 4,some (some 2),some 5⟩,false,true⟩,0),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],0,none,0,[(0,0)],1⟩),
    (.write (.make 9),⟨true,[(some ⟨⟨117,0,0,false,true,false,none⟩,some (some 2),⟨none,none,none,none⟩,false,true⟩,1),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],1,some (.reset 9 ⟨117,2,1,false,false,false,some 2⟩ false ⟨some 3,some 4,some (some 2),some 5⟩),0,[(0,0)],1⟩),
    (.write (.sub 9 7),⟨true,[(some ⟨⟨110,0,0,false,true,false,none⟩,some (some 2),⟨none,none,none,none⟩,false,true⟩,2),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],2,some (.balance 9 117),0,[(0,0)],1⟩),
    (.write (.make 10),⟨true,[(some ⟨⟨110,0,0,false,true,false,none⟩,some (some 2),⟨none,none,none,none⟩,false,true⟩,2),(some ⟨⟨62,0,0,false,true,false,none⟩,some (none),⟨none,none,none,none⟩,false,true⟩,1)],3,some (.reset 10 ⟨62,0,0,false,false,false,none⟩ false ⟨some 6,some 7,some (none),some 8⟩),0,[(0,0)],1⟩),
    (.save,⟨true,[(some ⟨⟨110,0,0,false,true,false,none⟩,some (some 2),⟨none,none,none,none⟩,false,true⟩,2),(some ⟨⟨62,0,0,false,true,false,none⟩,some (none),⟨none,none,none,none⟩,false,true⟩,1)],3,some (.reset 10 ⟨62,0,0,false,false,false,none⟩ false ⟨some 6,some 7,some (none),some 8⟩),0,[(0,0),(1,3)],2⟩),
    (.write (.make 9),⟨true,[(some ⟨⟨110,0,0,false,true,false,none⟩,some (some 2),⟨none,none,none,none⟩,false,true⟩,3),(some ⟨⟨62,0,0,false,true,false,none⟩,some (none),⟨none,none,none,none⟩,false,true⟩,1)],4,some (.reset 9 ⟨110,0,0,false,true,false,none⟩ true ⟨none,none,none,none⟩),0,[(0,0),(1,3)],2⟩),
    (.write (.nonce 9 9),⟨true,[(some ⟨⟨110,9,0,false,true,false,none⟩,some (some 2),⟨none,none,none,none⟩,false,true⟩,4),(some ⟨⟨62,0,0,false,true,false,none⟩,some (none),⟨none,none,none,none⟩,false,true⟩,1)],5,some (.nonce 9 0),0,[(0,0),(1,3)],2⟩),
    (.write (.restricted 9),⟨true,[(some ⟨⟨0,9,0,true,true,false,none⟩,some (some 2),⟨none,none,none,none⟩,false,true⟩,5),(some ⟨⟨62,0,0,false,true,false,none⟩,some (none),⟨none,none,none,none⟩,false,true⟩,1)],6,some (.destruct 9 false 110),0,[(0,0),(1,3)],2⟩),
    (.write (.make 9),⟨true,[(some ⟨⟨0,0,0,false,true,false,none⟩,some (some 2),⟨none,none,none,none⟩,false,true⟩,6),(some ⟨⟨62,0,0,false,true,false,none⟩,some (none),⟨none,none,none,none⟩,false,true⟩,1)],7,some (.reset 9 ⟨0,9,0,true,true,false,none⟩ true ⟨none,none,none,none⟩),0,[(0,0),(1,3)],2⟩),
    (.write (.add 9 8),⟨true,[(some ⟨⟨8,0,0,false,true,false,none⟩,some (some 2),⟨none,none,none,none⟩,false,true⟩,7),(some ⟨⟨62,0,0,false,true,false,none⟩,some (none),⟨none,none,none,none⟩,false,true⟩,1)],8,some (.balance 9 0),0,[(0,0),(1,3)],2⟩),
    (.write (.destruct 10),⟨true,[(some ⟨⟨8,0,0,false,true,false,none⟩,some (some 2),⟨none,none,none,none⟩,false,true⟩,7),(some ⟨⟨0,0,0,true,true,false,none⟩,some (none),⟨none,none,none,none⟩,false,true⟩,2)],9,some (.destruct 10 false 62),0,[(0,0),(1,3)],2⟩),
    (.write (.make 10),⟨true,[(some ⟨⟨8,0,0,false,true,false,none⟩,some (some 2),⟨none,none,none,none⟩,false,true⟩,7),(some ⟨⟨0,0,0,false,true,false,none⟩,some (none),⟨none,none,none,none⟩,false,true⟩,3)],10,some (.reset 10 ⟨0,0,0,true,true,false,none⟩ true ⟨none,none,none,none⟩),0,[(0,0),(1,3)],2⟩),
    (.restore 1,⟨true,[(some ⟨⟨110,0,0,false,true,false,none⟩,some (some 2),⟨none,none,none,none⟩,false,true⟩,2),(some ⟨⟨62,0,0,false,true,false,none⟩,some (none),⟨none,none,none,none⟩,false,true⟩,1)],3,some (.reset 10 ⟨62,0,0,false,false,false,none⟩ false ⟨some 6,some 7,some (none),some 8⟩),0,[(0,0)],2⟩),
    (.write (.set 10 0),⟨true,[(some ⟨⟨110,0,0,false,true,false,none⟩,some (some 2),⟨none,none,none,none⟩,false,true⟩,2),(some ⟨⟨0,0,0,false,true,false,none⟩,some (none),⟨none,none,none,none⟩,false,true⟩,2)],4,some (.balance 10 62),0,[(0,0)],2⟩),
    (.restore 0,⟨true,[(some ⟨⟨117,2,1,false,false,false,some 2⟩,none,⟨some 3,some 4,some (some 2),some 5⟩,false,true⟩,0),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],0,none,0,[],2⟩)]⟩,
  -- tombstone and resurrection
  ⟨[9,10],[(9,⟨⟨117,2,1,false,false,false,some 2⟩,none,⟨some 3,some 4,some (some 2),some 5⟩,false,true⟩),(10,⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩)],[
    (.write (.destruct 9),⟨true,[(some ⟨⟨0,2,1,true,false,false,some 2⟩,none,⟨some 3,some 4,some (some 2),some 5⟩,false,true⟩,1),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],1,some (.destruct 9 false 117),0,[],0⟩),
    (.write (.add 9 42),⟨true,[(some ⟨⟨42,2,1,true,false,false,some 2⟩,none,⟨some 3,some 4,some (some 2),some 5⟩,false,true⟩,2),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],2,some (.balance 9 0),0,[],0⟩),
    (.save,⟨true,[(some ⟨⟨42,2,1,true,false,false,some 2⟩,none,⟨some 3,some 4,some (some 2),some 5⟩,false,true⟩,2),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],2,some (.balance 9 0),0,[(0,2)],1⟩),
    (.finalise false,⟨true,[(some ⟨⟨42,2,1,true,false,true,some 2⟩,some (some 2),⟨none,none,none,none⟩,true,true⟩,0),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],0,none,0,[],1⟩),
    (.restore 0,⟨false,[(some ⟨⟨42,2,1,true,false,true,some 2⟩,some (some 2),⟨none,none,none,none⟩,true,true⟩,0),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],0,none,0,[],1⟩),
    (.save,⟨true,[(some ⟨⟨42,2,1,true,false,true,some 2⟩,some (some 2),⟨none,none,none,none⟩,true,true⟩,0),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],0,none,0,[(1,0)],2⟩),
    (.write (.make 9),⟨true,[(some ⟨⟨0,0,0,false,true,false,none⟩,some (some 2),⟨none,none,none,none⟩,true,true⟩,1),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],1,some (.reset 9 ⟨42,2,1,true,false,true,some 2⟩ true ⟨none,none,none,none⟩),0,[(1,0)],2⟩),
    (.write (.restricted 9),⟨true,[(some ⟨⟨0,0,0,true,true,false,none⟩,some (some 2),⟨none,none,none,none⟩,true,true⟩,2),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],2,some (.destruct 9 false 0),0,[(1,0)],2⟩),
    (.restore 1,⟨true,[(some ⟨⟨42,2,1,true,false,true,some 2⟩,some (some 2),⟨none,none,none,none⟩,true,true⟩,0),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],0,none,0,[],2⟩),
    (.save,⟨true,[(some ⟨⟨42,2,1,true,false,true,some 2⟩,some (some 2),⟨none,none,none,none⟩,true,true⟩,0),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],0,none,0,[(2,0)],3⟩),
    (.write (.sub 9 0),⟨true,[(some ⟨⟨0,0,0,false,true,false,none⟩,some (some 2),⟨none,none,none,none⟩,true,true⟩,1),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],1,some (.reset 9 ⟨42,2,1,true,false,true,some 2⟩ true ⟨none,none,none,none⟩),0,[(2,0)],3⟩),
    (.write (.nonce 9 17),⟨true,[(some ⟨⟨0,17,0,false,true,false,none⟩,some (some 2),⟨none,none,none,none⟩,true,true⟩,2),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],2,some (.nonce 9 0),0,[(2,0)],3⟩),
    (.restore 2,⟨true,[(some ⟨⟨42,2,1,true,false,true,some 2⟩,some (some 2),⟨none,none,none,none⟩,true,true⟩,0),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],0,none,0,[],3⟩),
    (.write (.set 9 52),⟨true,[(some ⟨⟨52,0,0,false,true,false,none⟩,some (some 2),⟨none,none,none,none⟩,true,true⟩,2),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],2,some (.balance 9 0),0,[],3⟩),
    (.finalise false,⟨true,[(some ⟨⟨52,0,0,false,false,false,none⟩,some (some 2),⟨none,none,none,none⟩,true,true⟩,0),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],0,none,0,[],3⟩),
    (.write (.restricted 9),⟨true,[(some ⟨⟨52,0,0,false,false,false,none⟩,some (some 2),⟨none,none,none,none⟩,true,true⟩,0),(some ⟨⟨62,0,0,false,false,false,none⟩,none,⟨some 6,some 7,some (none),some 8⟩,false,true⟩,0)],0,none,0,[],3⟩)]⟩,
  -- word boundaries and nonce
  ⟨[22],[],[
    (.save,⟨true,[(none,0)],0,none,0,[(0,0)],1⟩),
    (.write (.set 22 115792089237316195423570985008687907853269984665640564039457584007913129639935),⟨true,[(some ⟨⟨115792089237316195423570985008687907853269984665640564039457584007913129639935,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,2)],2,some (.balance 22 0),0,[(0,0)],1⟩),
    (.write (.add 22 1),⟨true,[(some ⟨⟨0,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,3)],3,some (.balance 22 115792089237316195423570985008687907853269984665640564039457584007913129639935),0,[(0,0)],1⟩),
    (.write (.nonce 22 18446744073709551615),⟨true,[(some ⟨⟨0,18446744073709551615,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,4)],4,some (.nonce 22 0),0,[(0,0)],1⟩),
    (.write (.add 22 0),⟨true,[(some ⟨⟨0,18446744073709551615,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,4)],4,some (.nonce 22 0),0,[(0,0)],1⟩),
    (.write (.refund 18446744073709551615),⟨true,[(some ⟨⟨0,18446744073709551615,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,4)],5,some (.refund 0),18446744073709551615,[(0,0)],1⟩),
    (.write (.refund 1),⟨true,[(some ⟨⟨0,18446744073709551615,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,4)],6,some (.refund 18446744073709551615),0,[(0,0)],1⟩),
    (.write (.sub 22 1),⟨true,[(some ⟨⟨115792089237316195423570985008687907853269984665640564039457584007913129639935,18446744073709551615,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,5)],7,some (.balance 22 0),0,[(0,0)],1⟩),
    (.restore 0,⟨true,[(none,0)],0,none,0,[],1⟩),
    (.restore 0,⟨false,[(none,0)],0,none,0,[],1⟩)]⟩,
  -- destruction before and after creation
  ⟨[41,42],[],[
    (.write (.destruct 41),⟨true,[(none,0),(none,0)],0,none,0,[],0⟩),
    (.write (.restricted 41),⟨true,[(none,0),(none,0)],0,none,0,[],0⟩),
    (.save,⟨true,[(none,0),(none,0)],0,none,0,[(0,0)],1⟩),
    (.write (.nonce 41 8),⟨true,[(some ⟨⟨0,8,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,2),(none,0)],2,some (.nonce 41 0),0,[(0,0)],1⟩),
    (.write (.add 41 0),⟨true,[(some ⟨⟨0,8,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,2),(none,0)],2,some (.nonce 41 0),0,[(0,0)],1⟩),
    (.write (.set 42 7),⟨true,[(some ⟨⟨0,8,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,2),(some ⟨⟨7,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,2)],4,some (.balance 42 0),0,[(0,0)],1⟩),
    (.save,⟨true,[(some ⟨⟨0,8,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,2),(some ⟨⟨7,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,2)],4,some (.balance 42 0),0,[(0,0),(1,4)],2⟩),
    (.write (.destruct 42),⟨true,[(some ⟨⟨0,8,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,2),(some ⟨⟨0,0,0,true,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,3)],5,some (.destruct 42 false 7),0,[(0,0),(1,4)],2⟩),
    (.write (.destruct 42),⟨true,[(some ⟨⟨0,8,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,2),(some ⟨⟨0,0,0,true,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,4)],6,some (.destruct 42 true 0),0,[(0,0),(1,4)],2⟩),
    (.write (.refund 9),⟨true,[(some ⟨⟨0,8,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,2),(some ⟨⟨0,0,0,true,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,4)],7,some (.refund 0),9,[(0,0),(1,4)],2⟩),
    (.write (.make 42),⟨true,[(some ⟨⟨0,8,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,2),(some ⟨⟨0,0,0,false,true,false,none⟩,some (none),⟨none,none,none,none⟩,false,false⟩,5)],8,some (.reset 42 ⟨0,0,0,true,true,false,none⟩ false ⟨none,none,none,none⟩),9,[(0,0),(1,4)],2⟩),
    (.write (.nonce 42 6),⟨true,[(some ⟨⟨0,8,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,2),(some ⟨⟨0,6,0,false,true,false,none⟩,some (none),⟨none,none,none,none⟩,false,false⟩,6)],9,some (.nonce 42 0),9,[(0,0),(1,4)],2⟩),
    (.restore 1,⟨true,[(some ⟨⟨0,8,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,2),(some ⟨⟨7,0,0,false,true,false,none⟩,none,⟨none,none,none,none⟩,false,false⟩,2)],4,some (.balance 42 0),0,[(0,0)],2⟩),
    (.restore 0,⟨true,[(none,0),(none,0)],0,none,0,[],2⟩)]⟩
]

end Ghost.AccountJournal

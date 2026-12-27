import Independent
import Choice
import UpdateCases
import Site
open Ghost.Updates

def installer : Asset := ⟨"install.sh",256,71⟩
def approval : Asset := ⟨"install.sh.root.sig",96,81⟩
def files : Publication :=
  ⟨[installer,approval],[(installer,13),(approval,15)],[(installer,13),(approval,15)],
    [approval.subject,installer.subject],41,41,41,true⟩

def ours : VersionRow := ⟨17,24,true⟩
def versions : List VersionRow := [⟨9,21,false⟩,ours,⟨15,23,true⟩]

example : recordedPublication files = true := by decide
example : beforePublishing 17 24 versions 3 4 5 [3,6] = true := by decide

def candidateRef : ReleaseRef := ⟨7,41,53,64⟩
def staged : List VersionRow := [⟨16,6,false⟩,⟨17,7,true⟩]
def verifiedPair : Approvals := ⟨fixture.offline,fixture.offline⟩
def publishSample (ctx : ReleaseRef) (keys : Approvals) (rows : List VersionRow) :=
  offlinePublication fixture keys (some 1) 200 2 17 rows candidateRef (some (ctx,1)) first

example : publishSample candidateRef verifiedPair staged = true := by decide
example : requests false [(.publication,old),(.timer,old),(.manual,finishRetry)] =
    [finishRetry] := by decide
example : requests true [(.oldUpdater,old),(.timer,finishRetry)] = [finishRetry] := by decide
example : log fixture (state 7 7) (requests false [(.manual,finishRetry)]) =
    [finishRetry] := by decide

import Independent
import Inventory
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

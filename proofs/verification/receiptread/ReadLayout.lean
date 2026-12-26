import ExtractedFields

namespace Ghost.ReceiptRead
open HeaderParse

def selectLayout (tags : Tags) (topics : List Bytes) (n : Nat) : Option Layout :=
  match topics with
  | [] => none
  | t :: rest =>
    let count := rest.length + 1
    if t = tags.commit then
      if commitTopics count ∧ n = commitBytes then some .commit else none
    else if t = tags.reveal then
      if !revealTopics count then none
      else if n = currentBytes then some .reveal
      else if n = revealBytes then some .shortReveal else none
    else if t = tags.policy then
      if policyTopics count ∧ n = policyBytes then some .policy else none
    else none

-- Preserve the first matching branch even for coincident digest labels.
def Recognized (tags : Tags) (ts : List Bytes) (width : Nat) : Layout → Prop
  | .commit => ts = [tags.commit] ∧ width = 468
  | .shortReveal =>
    tags.reveal ≠ tags.commit ∧ (∃ m, ts = [tags.reveal,m]) ∧ width = 248
  | .reveal =>
    tags.reveal ≠ tags.commit ∧ (∃ m, ts = [tags.reveal,m]) ∧ width = 472
  | .policy =>
    tags.policy ≠ tags.commit ∧ tags.policy ≠ tags.reveal ∧ (∃ m, ts = [tags.policy,m]) ∧ width = 504

theorem lengths :
    commitBytes = 468 ∧ revealBytes = 248 ∧ currentBytes = 472 ∧ policyBytes = 504 ∧
    noteBytes = 380 ∧ oldNote = 156 ∧ saltBytes = 16 ∧ markerSlot = 1 := by decide +kernel

theorem layoutIff {k ts n layout} :
    selectLayout k ts n = some layout ↔ Recognized k ts n layout := by
  cases ts with
  | nil => cases layout <;> simp [selectLayout,Recognized]
  | cons t rest =>
    have reveal : (∃ m, t :: rest = [k.reveal,m]) ↔ t = k.reveal ∧ rest.length = 1 := by
      cases rest with
      | nil => simp
      | cons a xs => simp
    have policy : (∃ m, t :: rest = [k.policy,m]) ↔ t = k.policy ∧ rest.length = 1 := by
      cases rest with
      | nil => simp
      | cons a xs => simp
    have commit : t :: rest = [k.commit] ↔ t = k.commit ∧ rest.length = 0 := by simp
    cases layout <;>
      simp only [selectLayout,Recognized,reveal,policy,commit,commitTopics,revealTopics,
        policyTopics,commitBytes,revealBytes,currentBytes,policyBytes,decide_eq_true_eq] <;>
      grind

def coinRecord (k : Tags) (l : Log) :=
  (selectLayout k l.topics l.data.length).map fun mode => decode mode l.topics l.data

theorem coinIff {k l r} : coinRecord k l = some r ↔
    ∃ mode, Recognized k l.topics l.data.length mode ∧ decode mode l.topics l.data = r := by
  simp only [coinRecord,Option.map_eq_some_iff,layoutIff]

theorem slicesFit {k ts n mode} (h : selectLayout k ts n = some mode) :
    40 ≤ n ∧
    match mode with
    | .commit => n = 40+32+noteBytes+saltBytes
    | .shortReveal => markerSlot < ts.length ∧ n = 40+oldNote+20+32 ∧ oldNote ≤ noteBytes
    | .reveal => markerSlot < ts.length ∧ n = 40+noteBytes+20+32
    | .policy => markerSlot < ts.length ∧ n = 40+noteBytes+20+32+32 := by
  have ok := layoutIff.mp h
  cases mode with
  | commit =>
    have width : n = 468 := ok.2
    subst n
    simp [noteBytes,saltBytes]
  | shortReveal =>
    obtain ⟨_,⟨m,rfl⟩,rfl⟩ := ok
    simp [markerSlot,oldNote,noteBytes]
  | reveal =>
    obtain ⟨_,⟨m,rfl⟩,rfl⟩ := ok
    simp [markerSlot,noteBytes]
  | policy =>
    obtain ⟨_,_,⟨m,rfl⟩,rfl⟩ := ok
    simp [markerSlot,noteBytes]

#print axioms lengths
#print axioms layoutIff
#print axioms coinIff
#print axioms slicesFit

end Ghost.ReceiptRead

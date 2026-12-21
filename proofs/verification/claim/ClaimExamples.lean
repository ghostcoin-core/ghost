import ClaimBackup

namespace Ghost.Claim

def last : Coin := ⟨1, 18446744073709551615, 100⟩
def first : Coin := ⟨1, 0, 100⟩
def quote : Quote := ⟨4, 4⟩

theorem validTransfer :
    plan last quote (.claim 2 (some 2)) = some ⟨0, 0, ⟨2, 0, 96⟩⟩ := by decide

theorem badBackup :
    plan last quote (.claim 2 none) = none ∧
    plan last quote (.claim 2 (some 3)) = none ∧
    plan first quote (.claim 1 (some 1)) = none := by decide

theorem noWrap :
    plan last quote (.part 1 1) = none ∧ plan last quote (.full 1) = none := by decide

theorem oneUnit :
    plan first quote (.part 7 95) = some ⟨7, 95, ⟨1, 1, 1⟩⟩ ∧
    plan first quote (.part 7 96) = none ∧
    plan first quote (.full 7) = some ⟨7, 96, ⟨1, 1, 0⟩⟩ := by decide

theorem feeCeiling :
    plan first ⟨4, 3⟩ (.claim 2 (some 2)) = none ∧
    plan first ⟨100, 100⟩ (.claim 2 (some 2)) = none := by decide

theorem sample :
    wrong ⟨1, 17, 24⟩ id (fun i => if i = 17 then 0 else i) = [17] ∧
    wrong ⟨1, 17, 24⟩ id (fun i => if i = 12 then 0 else i) = [] := by decide

end Ghost.Claim

#print axioms Ghost.Claim.validTransfer
#print axioms Ghost.Claim.badBackup
#print axioms Ghost.Claim.noWrap
#print axioms Ghost.Claim.oneUnit
#print axioms Ghost.Claim.feeCeiling
#print axioms Ghost.Claim.sample

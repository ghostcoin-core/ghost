import BatchRows

namespace Ghost.Display

theorem batchReader :
    limits = (64, 4096, 16777216) ∧ idRows.length = 8 ∧ costRows.length = 7 ∧
    idRows.all (fun (ids,ok) => fitsBatch 1 3 ids == ok) = true ∧
    costRows.all (fun (sizes,cap,left) => payBytes cap sizes == left) = true := by
  decide +kernel

end Ghost.Display

#print axioms Ghost.Display.batchReader

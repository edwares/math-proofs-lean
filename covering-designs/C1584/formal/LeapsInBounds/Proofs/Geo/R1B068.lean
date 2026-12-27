import LeapsInBounds.Proofs.Geo.Wide
import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.OneData

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passR1B068 : allOK 0 StarTable.ClassOne.catalog [1247] := by
  simp only [allOK, ← Search.Fast.testEq, ← Search.Wide.testEq]
  decide +kernel

#print axioms passR1B068
end C1584.Geo.CheckAll

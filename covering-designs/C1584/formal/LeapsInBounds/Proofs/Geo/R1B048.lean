import LeapsInBounds.Proofs.Geo.Wide
import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.OneData

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passR1B048 : allOK 0 StarTable.ClassOne.catalog [2037] := by
  simp only [allOK, ← Search.Fast.testEq, ← Search.Wide.testEq]
  decide +kernel

#print axioms passR1B048
end C1584.Geo.CheckAll

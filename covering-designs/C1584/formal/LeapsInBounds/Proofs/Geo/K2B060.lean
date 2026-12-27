import LeapsInBounds.Proofs.Geo.Wide
import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.ClassTwo

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passK2B060 : allOK 1 catalogTwo [1009] := by
  simp only [allOK, ← Search.Fast.testEq, ← Search.Wide.testEq]
  decide +kernel

#print axioms passK2B060
end C1584.Geo.CheckAll

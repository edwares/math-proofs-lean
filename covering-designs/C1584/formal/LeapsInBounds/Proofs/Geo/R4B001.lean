import LeapsInBounds.Proofs.Geo.Wide
import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.ClassFour

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passR4B001 : allOK 3 catalogFour [1117,221,1141] := by
  simp only [allOK, ← Search.Fast.testEq, ← Search.Wide.testEq]
  decide +kernel

#print axioms passR4B001
end C1584.Geo.CheckAll

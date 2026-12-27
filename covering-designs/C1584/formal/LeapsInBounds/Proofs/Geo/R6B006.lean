import LeapsInBounds.Proofs.Geo.Wide
import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.ClassSix

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passR6B006 : allOK 5 catalogSix [1117,1357] := by
  simp only [allOK, ← Search.Fast.testEq, ← Search.Wide.testEq]
  decide +kernel

#print axioms passR6B006
end C1584.Geo.CheckAll

import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.ClassFour

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passK4B001 : allOK 3 catalogFour [1535,95,125,119] := by
  unfold allOK
  decide +kernel

#print axioms passK4B001
end C1584.Geo.CheckAll

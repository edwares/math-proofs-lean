import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.ClassTwo

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passK2B023 : allOK 1 catalogTwo [461,497] := by
  unfold allOK
  decide +kernel

#print axioms passK2B023
end C1584.Geo.CheckAll

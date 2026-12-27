import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.ClassTwo

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passK2B015 : allOK 1 catalogTwo [980,159] := by
  unfold allOK
  decide +kernel

#print axioms passK2B015
end C1584.Geo.CheckAll

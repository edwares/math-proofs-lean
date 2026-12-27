import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.ClassTwo

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passK2B005 : allOK 1 catalogTwo [655,963,636] := by
  unfold allOK
  decide +kernel

#print axioms passK2B005
end C1584.Geo.CheckAll

import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.ClassSix

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passK6B001 : allOK 5 catalogSix [3551,1167,3207,3213] := by
  unfold allOK
  decide +kernel

#print axioms passK6B001
end C1584.Geo.CheckAll

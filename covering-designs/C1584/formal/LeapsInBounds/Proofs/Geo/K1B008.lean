import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.OneData

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passK1B008 : allOK 0 StarTable.ClassOne.catalog [1613,1628,1740,2045,2039] := by
  unfold allOK
  decide +kernel

#print axioms passK1B008
end C1584.Geo.CheckAll

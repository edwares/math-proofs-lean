import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.OneData

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passK1B009 : allOK 0 StarTable.ClassOne.catalog [1791,2015] := by
  unfold allOK
  decide +kernel

#print axioms passK1B009
end C1584.Geo.CheckAll

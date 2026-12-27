import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.OneData

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passK1B004 : allOK 0 StarTable.ClassOne.catalog [1587,1589,1596,1713,1776,1923,1925,1932,1937,1988,2000,125,189,497,573,753,909,915,972,1085] := by
  unfold allOK
  decide +kernel

#print axioms passK1B004
end C1584.Geo.CheckAll

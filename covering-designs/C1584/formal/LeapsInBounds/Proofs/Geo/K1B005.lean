import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.OneData

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passK1B005 : allOK 0 StarTable.ClassOne.catalog [1265,1421,1427,1484,1940,917,924,963,965,977,980,1429,1436,1475,1477,1489,1492,413,461,467] := by
  unfold allOK
  decide +kernel

#print axioms passK1B005
end C1584.Geo.CheckAll

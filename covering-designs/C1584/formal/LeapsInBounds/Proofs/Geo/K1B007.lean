import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.OneData

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passK1B007 : allOK 0 StarTable.ClassOne.catalog [1685,605,717,725,732,1745,1733,1621,1748] := by
  unfold allOK
  decide +kernel

#print axioms passK1B007
end C1584.Geo.CheckAll

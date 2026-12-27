import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.OneData

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passK1B006 : allOK 0 StarTable.ClassOne.catalog [476,1235,1619,1683,1731,469,723,1649,1985,1181,2047,221,669,1117,1244,1677,1692,1229,1565,1237] := by
  unfold allOK
  decide +kernel

#print axioms passK1B006
end C1584.Geo.CheckAll

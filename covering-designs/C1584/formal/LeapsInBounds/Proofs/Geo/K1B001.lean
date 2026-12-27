import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.OneData

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passK1B001 : allOK 0 StarTable.ClassOne.catalog [63,95,119,159,183,207,215,399,407,455,500,543,567,591,599,655,663,711,756,903] := by
  unfold allOK
  decide +kernel

#print axioms passK1B001
end C1584.Geo.CheckAll

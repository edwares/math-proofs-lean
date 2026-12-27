import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.OneData

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passK1B003 : allOK 0 StarTable.ClassOne.catalog [252,435,437,444,627,629,636,691,693,700,945,1008,1139,1141,1148,1203,1205,1212,1457,1520] := by
  unfold allOK
  decide +kernel

#print axioms passK1B003
end C1584.Geo.CheckAll

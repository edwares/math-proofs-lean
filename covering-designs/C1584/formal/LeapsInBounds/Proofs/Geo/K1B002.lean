import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.OneData

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem passK1B002 : allOK 0 StarTable.ClassOne.catalog [948,1055,1079,1103,1111,1167,1175,1223,1268,1415,1460,1551,1559,1607,1652,1671,1716,1968,243,245] := by
  unfold allOK
  decide +kernel

#print axioms passK1B002
end C1584.Geo.CheckAll

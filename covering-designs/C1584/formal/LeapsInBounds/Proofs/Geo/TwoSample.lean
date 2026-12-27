import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.ClassTwo

/-! Short notation for a term proved by a separate kernel reduction.
This pair of groups exercises the compact proof format. -/
namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

local macro "check₂" xs:term:max : term =>
  `(show allOK 1 catalogTwo $xs from by unfold allOK; decide +kernel)

theorem sample2 : allOK 1 catalogTwo [693,700,917,903,909,924] :=
  join (check₂ [693,700,917]) (check₂ [903,909,924])

#print axioms sample2
end C1584.Geo.CheckAll

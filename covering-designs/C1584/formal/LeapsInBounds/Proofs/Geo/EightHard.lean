import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem eight639 : Pruned.pass (trial 639) = true := by decide +kernel
#print axioms eight639
end C1584.Geo.Search

import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch03 : List Nat := [1589,1103,1148]
theorem passed03 : ∀ m ∈ batch03, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed03
end C1584.Geo.Search

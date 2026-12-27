import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch116 : List Nat := [255]
theorem passed116 : ∀ m ∈ batch116, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed116
end C1584.Geo.Search

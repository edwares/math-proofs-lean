import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch31 : List Nat := [700,252]
theorem passed31 : ∀ m ∈ batch31, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed31
end C1584.Geo.Search

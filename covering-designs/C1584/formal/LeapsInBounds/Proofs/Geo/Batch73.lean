import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch73 : List Nat := [1777]
theorem passed73 : ∀ m ∈ batch73, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed73
end C1584.Geo.Search

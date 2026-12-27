import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch04 : List Nat := [1559,1565,1587]
theorem passed04 : ∀ m ∈ batch04, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed04
end C1584.Geo.Search

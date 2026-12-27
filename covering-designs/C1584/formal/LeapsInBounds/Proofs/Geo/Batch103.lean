import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch103 : List Nat := [1599]
theorem passed103 : ∀ m ∈ batch103, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed103
end C1584.Geo.Search

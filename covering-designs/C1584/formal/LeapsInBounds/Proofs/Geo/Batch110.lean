import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch110 : List Nat := [1788]
theorem passed110 : ∀ m ∈ batch110, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed110
end C1584.Geo.Search

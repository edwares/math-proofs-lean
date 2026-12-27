import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch46 : List Nat := [1717]
theorem passed46 : ∀ m ∈ batch46, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed46
end C1584.Geo.Search

import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch27 : List Nat := [691,663]
theorem passed27 : ∀ m ∈ batch27, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed27
end C1584.Geo.Search

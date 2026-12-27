import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch35 : List Nat := [753]
theorem passed35 : ∀ m ∈ batch35, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed35
end C1584.Geo.Search

import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch48 : List Nat := [1629]
theorem passed48 : ∀ m ∈ batch48, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed48
end C1584.Geo.Search

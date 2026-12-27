import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch08 : List Nat := [1551,1237,1244]
theorem passed08 : ∀ m ∈ batch08, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed08
end C1584.Geo.Search

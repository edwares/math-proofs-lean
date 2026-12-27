import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch89 : List Nat := [1655]
theorem passed89 : ∀ m ∈ batch89, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed89
end C1584.Geo.Search

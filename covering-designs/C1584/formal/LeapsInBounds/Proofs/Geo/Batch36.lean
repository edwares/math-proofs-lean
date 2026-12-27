import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch36 : List Nat := [655]
theorem passed36 : ∀ m ∈ batch36, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed36
end C1584.Geo.Search

import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch68 : List Nat := [1276]
theorem passed68 : ∀ m ∈ batch68, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed68
end C1584.Geo.Search

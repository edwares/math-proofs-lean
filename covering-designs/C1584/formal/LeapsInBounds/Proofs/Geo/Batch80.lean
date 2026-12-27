import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch80 : List Nat := [1725]
theorem passed80 : ∀ m ∈ batch80, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed80
end C1584.Geo.Search

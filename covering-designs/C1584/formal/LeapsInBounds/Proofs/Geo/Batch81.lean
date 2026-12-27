import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch81 : List Nat := [1695]
theorem passed81 : ∀ m ∈ batch81, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed81
end C1584.Geo.Search

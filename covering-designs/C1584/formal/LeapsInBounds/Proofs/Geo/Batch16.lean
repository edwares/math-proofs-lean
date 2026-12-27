import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch16 : List Nat := [119,543]
theorem passed16 : ∀ m ∈ batch16, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed16
end C1584.Geo.Search

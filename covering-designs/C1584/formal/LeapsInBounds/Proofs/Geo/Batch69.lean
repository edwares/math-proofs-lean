import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch69 : List Nat := [1660]
theorem passed69 : ∀ m ∈ batch69, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed69
end C1584.Geo.Search

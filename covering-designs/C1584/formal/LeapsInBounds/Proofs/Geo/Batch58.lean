import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch58 : List Nat := [1597]
theorem passed58 : ∀ m ∈ batch58, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed58
end C1584.Geo.Search

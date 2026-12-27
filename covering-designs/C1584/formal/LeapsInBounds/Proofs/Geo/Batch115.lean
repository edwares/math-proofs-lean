import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch115 : List Nat := [703]
theorem passed115 : ∀ m ∈ batch115, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed115
end C1584.Geo.Search

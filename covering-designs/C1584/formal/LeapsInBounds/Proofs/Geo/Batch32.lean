import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch32 : List Nat := [1745,1748]
theorem passed32 : ∀ m ∈ batch32, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed32
end C1584.Geo.Search

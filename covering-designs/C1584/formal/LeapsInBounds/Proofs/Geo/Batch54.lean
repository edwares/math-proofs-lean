import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch54 : List Nat := [1213]
theorem passed54 : ∀ m ∈ batch54, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed54
end C1584.Geo.Search

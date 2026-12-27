import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch78 : List Nat := [1741]
theorem passed78 : ∀ m ∈ batch78, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed78
end C1584.Geo.Search

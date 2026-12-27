import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch113 : List Nat := [759]
theorem passed113 : ∀ m ∈ batch113, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed113
end C1584.Geo.Search

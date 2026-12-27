import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch57 : List Nat := [1245]
theorem passed57 : ∀ m ∈ batch57, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed57
end C1584.Geo.Search

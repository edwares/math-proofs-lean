import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch105 : List Nat := [1151]
theorem passed105 : ∀ m ∈ batch105, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed105
end C1584.Geo.Search

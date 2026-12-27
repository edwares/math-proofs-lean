import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch102 : List Nat := [727]
theorem passed102 : ∀ m ∈ batch102, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed102
end C1584.Geo.Search

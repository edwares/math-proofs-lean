import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch37 : List Nat := [711]
theorem passed37 : ∀ m ∈ batch37, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed37
end C1584.Geo.Search

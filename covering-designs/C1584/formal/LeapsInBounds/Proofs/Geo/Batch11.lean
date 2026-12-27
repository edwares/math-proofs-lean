import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch11 : List Nat := [1713,1167]
theorem passed11 : ∀ m ∈ batch11, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed11
end C1584.Geo.Search

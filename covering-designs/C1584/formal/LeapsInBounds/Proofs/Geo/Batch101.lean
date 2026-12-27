import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch101 : List Nat := [671]
theorem passed101 : ∀ m ∈ batch101, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed101
end C1584.Geo.Search

import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch49 : List Nat := [1591]
theorem passed49 : ∀ m ∈ batch49, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed49
end C1584.Geo.Search

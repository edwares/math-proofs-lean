import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch53 : List Nat := [1653]
theorem passed53 : ∀ m ∈ batch53, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed53
end C1584.Geo.Search

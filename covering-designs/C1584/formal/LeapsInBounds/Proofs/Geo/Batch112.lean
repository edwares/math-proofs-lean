import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch112 : List Nat := [735]
theorem passed112 : ∀ m ∈ batch112, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed112
end C1584.Geo.Search

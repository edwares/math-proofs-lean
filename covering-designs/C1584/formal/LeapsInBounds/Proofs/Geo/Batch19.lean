import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch19 : List Nat := [1268,1652]
theorem passed19 : ∀ m ∈ batch19, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed19
end C1584.Geo.Search

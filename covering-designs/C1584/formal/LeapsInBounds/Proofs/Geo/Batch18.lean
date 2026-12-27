import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch18 : List Nat := [1716,95]
theorem passed18 : ∀ m ∈ batch18, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed18
end C1584.Geo.Search

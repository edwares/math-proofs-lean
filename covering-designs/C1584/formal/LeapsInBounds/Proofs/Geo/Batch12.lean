import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch12 : List Nat := [1607,1671]
theorem passed12 : ∀ m ∈ batch12, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed12
end C1584.Geo.Search

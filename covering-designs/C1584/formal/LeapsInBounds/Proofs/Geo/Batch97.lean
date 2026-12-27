import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch97 : List Nat := [1661]
theorem passed97 : ∀ m ∈ batch97, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed97
end C1584.Geo.Search

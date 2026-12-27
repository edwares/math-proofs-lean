import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch41 : List Nat := [1087]
theorem passed41 : ∀ m ∈ batch41, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed41
end C1584.Geo.Search

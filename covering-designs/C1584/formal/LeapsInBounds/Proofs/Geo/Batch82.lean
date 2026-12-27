import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch82 : List Nat := [1277]
theorem passed82 : ∀ m ∈ batch82, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed82
end C1584.Geo.Search

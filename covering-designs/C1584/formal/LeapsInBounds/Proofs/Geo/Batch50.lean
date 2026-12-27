import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch50 : List Nat := [1749]
theorem passed50 : ∀ m ∈ batch50, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed50
end C1584.Geo.Search

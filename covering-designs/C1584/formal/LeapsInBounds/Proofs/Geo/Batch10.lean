import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch10 : List Nat := [1619,1677]
theorem passed10 : ∀ m ∈ batch10, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed10
end C1584.Geo.Search

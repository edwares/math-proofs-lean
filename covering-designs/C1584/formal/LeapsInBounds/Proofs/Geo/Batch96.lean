import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch96 : List Nat := [127]
theorem passed96 : ∀ m ∈ batch96, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed96
end C1584.Geo.Search

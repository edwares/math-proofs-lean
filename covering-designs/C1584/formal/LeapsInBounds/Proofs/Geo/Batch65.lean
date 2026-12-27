import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch65 : List Nat := [1715]
theorem passed65 : ∀ m ∈ batch65, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed65
end C1584.Geo.Search

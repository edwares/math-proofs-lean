import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch09 : List Nat := [63,1265]
theorem passed09 : ∀ m ∈ batch09, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed09
end C1584.Geo.Search

import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch74 : List Nat := [1747]
theorem passed74 : ∀ m ∈ batch74, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed74
end C1584.Geo.Search

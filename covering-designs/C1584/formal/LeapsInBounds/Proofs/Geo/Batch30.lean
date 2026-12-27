import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch30 : List Nat := [207,636]
theorem passed30 : ∀ m ∈ batch30, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed30
end C1584.Geo.Search

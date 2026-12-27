import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch22 : List Nat := [189,1731]
theorem passed22 : ∀ m ∈ batch22, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed22
end C1584.Geo.Search

import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch61 : List Nat := [1780]
theorem passed61 : ∀ m ∈ batch61, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed61
end C1584.Geo.Search

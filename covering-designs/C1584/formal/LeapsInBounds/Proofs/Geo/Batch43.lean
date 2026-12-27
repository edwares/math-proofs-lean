import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch43 : List Nat := [1143]
theorem passed43 : ∀ m ∈ batch43, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed43
end C1584.Geo.Search

import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch76 : List Nat := [1231]
theorem passed76 : ∀ m ∈ batch76, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed76
end C1584.Geo.Search

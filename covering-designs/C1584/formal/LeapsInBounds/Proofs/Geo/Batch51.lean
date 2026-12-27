import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch51 : List Nat := [1239]
theorem passed51 : ∀ m ∈ batch51, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed51
end C1584.Geo.Search

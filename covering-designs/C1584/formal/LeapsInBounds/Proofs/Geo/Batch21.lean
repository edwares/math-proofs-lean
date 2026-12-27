import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch21 : List Nat := [1229,1223]
theorem passed21 : ∀ m ∈ batch21, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed21
end C1584.Geo.Search

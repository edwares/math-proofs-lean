import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch70 : List Nat := [1615]
theorem passed70 : ∀ m ∈ batch70, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed70
end C1584.Geo.Search

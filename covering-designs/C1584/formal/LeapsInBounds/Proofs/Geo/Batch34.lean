import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch34 : List Nat := [1733,723]
theorem passed34 : ∀ m ∈ batch34, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed34
end C1584.Geo.Search

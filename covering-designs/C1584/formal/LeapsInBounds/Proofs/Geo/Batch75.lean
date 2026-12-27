import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch75 : List Nat := [1756]
theorem passed75 : ∀ m ∈ batch75, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed75
end C1584.Geo.Search

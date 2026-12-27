import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch40 : List Nat := [1776]
theorem passed40 : ∀ m ∈ batch40, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed40
end C1584.Geo.Search

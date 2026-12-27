import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch26 : List Nat := [245,693]
theorem passed26 : ∀ m ∈ batch26, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed26
end C1584.Geo.Search

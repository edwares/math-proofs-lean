import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch25 : List Nat := [1740,215]
theorem passed25 : ∀ m ∈ batch25, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed25
end C1584.Geo.Search

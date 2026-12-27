import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch15 : List Nat := [183,1613]
theorem passed15 : ∀ m ∈ batch15, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed15
end C1584.Geo.Search

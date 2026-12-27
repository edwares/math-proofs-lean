import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch17 : List Nat := [567,573]
theorem passed17 : ∀ m ∈ batch17, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed17
end C1584.Geo.Search

import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch106 : List Nat := [755]
theorem passed106 : ∀ m ∈ batch106, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed106
end C1584.Geo.Search

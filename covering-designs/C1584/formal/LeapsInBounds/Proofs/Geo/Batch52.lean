import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch52 : List Nat := [1269]
theorem passed52 : ∀ m ∈ batch52, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed52
end C1584.Geo.Search

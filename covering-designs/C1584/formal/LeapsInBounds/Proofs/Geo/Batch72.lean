import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch72 : List Nat := [1267]
theorem passed72 : ∀ m ∈ batch72, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed72
end C1584.Geo.Search

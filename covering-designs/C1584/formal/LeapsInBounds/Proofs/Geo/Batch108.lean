import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch108 : List Nat := [1743]
theorem passed108 : ∀ m ∈ batch108, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed108
end C1584.Geo.Search

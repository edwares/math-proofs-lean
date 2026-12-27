import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch85 : List Nat := [1271]
theorem passed85 : ∀ m ∈ batch85, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed85
end C1584.Geo.Search

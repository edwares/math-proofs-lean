import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch24 : List Nat := [605,629]
theorem passed24 : ∀ m ∈ batch24, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed24
end C1584.Geo.Search

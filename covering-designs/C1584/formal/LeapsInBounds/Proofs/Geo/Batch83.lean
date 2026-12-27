import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch83 : List Nat := [191]
theorem passed83 : ∀ m ∈ batch83, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed83
end C1584.Geo.Search

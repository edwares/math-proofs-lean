import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch28 : List Nat := [243,627]
theorem passed28 : ∀ m ∈ batch28, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed28
end C1584.Geo.Search

import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch62 : List Nat := [1751]
theorem passed62 : ∀ m ∈ batch62, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed62
end C1584.Geo.Search

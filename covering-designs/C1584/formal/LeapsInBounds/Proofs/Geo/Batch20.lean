import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch20 : List Nat := [125,159]
theorem passed20 : ∀ m ∈ batch20, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed20
end C1584.Geo.Search

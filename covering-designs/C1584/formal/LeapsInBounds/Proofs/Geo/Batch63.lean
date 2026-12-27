import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch63 : List Nat := [1757]
theorem passed63 : ∀ m ∈ batch63, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed63
end C1584.Geo.Search

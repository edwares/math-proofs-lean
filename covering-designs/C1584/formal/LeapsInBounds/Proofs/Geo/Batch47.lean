import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch47 : List Nat := [1687]
theorem passed47 : ∀ m ∈ batch47, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed47
end C1584.Geo.Search

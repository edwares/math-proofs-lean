import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch109 : List Nat := [719]
theorem passed109 : ∀ m ∈ batch109, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed109
end C1584.Geo.Search

import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch07 : List Nat := [1205,1621,1212]
theorem passed07 : ∀ m ∈ batch07, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed07
end C1584.Geo.Search

import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch13 : List Nat := [1685,1235]
theorem passed13 : ∀ m ∈ batch13, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed13
end C1584.Geo.Search

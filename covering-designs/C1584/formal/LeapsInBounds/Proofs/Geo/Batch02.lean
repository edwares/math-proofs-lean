import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch02 : List Nat := [1141,1117,1111]
theorem passed02 : ∀ m ∈ batch02, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed02
end C1584.Geo.Search

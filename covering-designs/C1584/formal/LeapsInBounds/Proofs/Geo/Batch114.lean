import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch114 : List Nat := [765]
theorem passed114 : ∀ m ∈ batch114, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed114
end C1584.Geo.Search

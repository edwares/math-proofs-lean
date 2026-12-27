import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch06 : List Nat := [1692,1175,1203]
theorem passed06 : ∀ m ∈ batch06, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed06
end C1584.Geo.Search

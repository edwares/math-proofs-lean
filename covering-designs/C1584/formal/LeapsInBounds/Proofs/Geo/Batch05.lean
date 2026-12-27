import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch05 : List Nat := [1181,1683,1596]
theorem passed05 : ∀ m ∈ batch05, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed05
end C1584.Geo.Search

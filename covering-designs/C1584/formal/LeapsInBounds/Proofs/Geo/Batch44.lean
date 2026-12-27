import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch44 : List Nat := [1149]
theorem passed44 : ∀ m ∈ batch44, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed44
end C1584.Geo.Search

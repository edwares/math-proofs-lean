import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch93 : List Nat := [757]
theorem passed93 : ∀ m ∈ batch93, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed93
end C1584.Geo.Search

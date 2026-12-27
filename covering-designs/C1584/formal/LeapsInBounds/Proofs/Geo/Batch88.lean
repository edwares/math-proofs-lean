import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch88 : List Nat := [1247]
theorem passed88 : ∀ m ∈ batch88, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed88
end C1584.Geo.Search

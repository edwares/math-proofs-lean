import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch111 : List Nat := [1779]
theorem passed111 : ∀ m ∈ batch111, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed111
end C1584.Geo.Search

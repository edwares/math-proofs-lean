import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch14 : List Nat := [1628,1649]
theorem passed14 : ∀ m ∈ batch14, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed14
end C1584.Geo.Search

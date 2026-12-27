import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch29 : List Nat := [669,591]
theorem passed29 : ∀ m ∈ batch29, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed29
end C1584.Geo.Search

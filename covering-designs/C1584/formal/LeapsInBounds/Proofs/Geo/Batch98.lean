import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch98 : List Nat := [223]
theorem passed98 : ∀ m ∈ batch98, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed98
end C1584.Geo.Search

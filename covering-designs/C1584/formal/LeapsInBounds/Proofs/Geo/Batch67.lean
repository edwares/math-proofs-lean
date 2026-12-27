import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch67 : List Nat := [1724]
theorem passed67 : ∀ m ∈ batch67, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed67
end C1584.Geo.Search

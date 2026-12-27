import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch91 : List Nat := [637]
theorem passed91 : ∀ m ∈ batch91, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed91
end C1584.Geo.Search

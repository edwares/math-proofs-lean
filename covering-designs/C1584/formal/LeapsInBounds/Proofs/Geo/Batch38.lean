import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch38 : List Nat := [717]
theorem passed38 : ∀ m ∈ batch38, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed38
end C1584.Geo.Search

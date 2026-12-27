import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch77 : List Nat := [1735]
theorem passed77 : ∀ m ∈ batch77, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed77
end C1584.Geo.Search

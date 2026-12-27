import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch104 : List Nat := [1215]
theorem passed104 : ∀ m ∈ batch104, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed104
end C1584.Geo.Search

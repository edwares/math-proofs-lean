import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch33 : List Nat := [732,725]
theorem passed33 : ∀ m ∈ batch33, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed33
end C1584.Geo.Search

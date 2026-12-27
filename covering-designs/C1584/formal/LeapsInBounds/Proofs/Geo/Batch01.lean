import LeapsInBounds.Proofs.Geo.Trial

namespace C1584.Geo.Search
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def batch01 : List Nat := [1079,1085,1055,1139]
theorem passed01 : ∀ m ∈ batch01, Pruned.pass (trial m) = true := by decide +kernel

#print axioms passed01
end C1584.Geo.Search

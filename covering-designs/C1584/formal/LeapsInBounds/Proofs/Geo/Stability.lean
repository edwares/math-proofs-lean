import LeapsInBounds.Proofs.Geo.GenericSym
import LeapsInBounds.Proofs.Geo.OneData
import LeapsInBounds.Proofs.Geo.ClassTwo
import LeapsInBounds.Proofs.Geo.ClassFour

namespace C1584.Geo.CheckAll
open StarTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536
set_option Elab.async false

private theorem a : ∀ i ∈ [0,2], Stable 0 ClassOne.catalog i := by decide +kernel
private theorem b : ∀ i ∈ [4,7], Stable 0 ClassOne.catalog i := by decide +kernel
theorem stable1 : ∀ i ∈ [0,2,4,7], Stable 0 ClassOne.catalog i := by
  intro i hi
  exact (List.mem_append.mp (show i ∈ [0,2] ++ [4,7] from hi)).elim (a i) (b i)
theorem stable2 : ∀ i ∈ [0,2,4,7], Stable 1 catalogTwo i := by decide +kernel
theorem stable4 : ∀ i ∈ [0,2,4], Stable 3 catalogFour i := by decide +kernel

#print axioms stable1
#print axioms stable2
#print axioms stable4
end C1584.Geo.CheckAll

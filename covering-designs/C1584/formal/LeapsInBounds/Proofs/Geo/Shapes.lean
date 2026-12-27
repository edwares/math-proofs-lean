import LeapsInBounds.Proofs.Geo.Deduction
import LeapsInBounds.Proofs.Geo.OneData
import LeapsInBounds.Proofs.Geo.ClassTwo
import LeapsInBounds.Proofs.Geo.ClassFour
import LeapsInBounds.Proofs.Geo.ClassSix

namespace C1584.Geo
open StarTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem shape1 : Recognition.Shape ClassOne.catalog := by decide +kernel
theorem shape2 : Recognition.Shape catalogTwo := by decide +kernel
theorem shape4 : Recognition.Shape catalogFour := by decide +kernel
theorem shape6 : Recognition.Shape catalogSix := by decide +kernel

#print axioms shape1
#print axioms shape2
#print axioms shape4
#print axioms shape6
end C1584.Geo

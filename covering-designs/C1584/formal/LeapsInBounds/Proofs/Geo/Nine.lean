import LeapsInBounds.Proofs.Geo.Ten

namespace C1584.Geo.Search
open Scan
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def nine (j : Nat) := ten.set j ((ten[j]?.getD (0,false)).1,false)
theorem passNine0 : pass (nine 0) = true := by decide +kernel
theorem passNine1 : pass (nine 1) = true := by decide +kernel
theorem passNine2 : pass (nine 2) = true := by decide +kernel
theorem passNine3 : pass (nine 3) = true := by decide +kernel
theorem passNine4 : pass (nine 4) = true := by decide +kernel
theorem passNine5 : pass (nine 5) = true := by decide +kernel
theorem passNine6 : pass (nine 6) = true := by decide +kernel
theorem passNine7 : pass (nine 7) = true := by decide +kernel
theorem passNine9 : pass (nine 9) = true := by decide +kernel
theorem passNine10 : pass (nine 10) = true := by decide +kernel
end C1584.Geo.Search

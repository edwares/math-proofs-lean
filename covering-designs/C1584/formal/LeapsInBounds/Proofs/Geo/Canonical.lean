import LeapsInBounds.Proofs.Geo.Shapes
import LeapsInBounds.Proofs.Geo.Stability

namespace C1584.Geo
open CheckAll StarTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536

theorem stable6 : ∀ i ∈ [0,2,10], Stable 5 catalogSix i := by decide +kernel

theorem one_canonical (h : canonicalPass 0 ClassOne.catalog [0,2,4,7]) :
    CatalogOf 0 ClassOne.catalog := of_canonical shape1 stable1 h

theorem two_canonical (h : canonicalPass 1 catalogTwo [0,2,4,7]) : Other 1 :=
  otherTwo_of_catalog (of_canonical shape2 stable2 h)

theorem four_canonical (h : canonicalPass 3 catalogFour [0,2,4]) : Other 3 :=
  otherFour_of_catalog (of_canonical shape4 stable4 h)

theorem six_canonical (h : canonicalPass 5 catalogSix [0,2,10]) : Other 5 :=
  otherSix_of_catalog (of_canonical shape6 stable6 h)

#print axioms one_canonical
#print axioms two_canonical
#print axioms four_canonical
#print axioms six_canonical
end C1584.Geo

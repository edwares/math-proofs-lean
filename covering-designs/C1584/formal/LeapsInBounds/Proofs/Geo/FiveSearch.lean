import LeapsInBounds.Proofs.Geo.Shapes
import LeapsInBounds.Proofs.Geo.First
import LeapsInBounds.Proofs.Geo.FiniteThree

namespace C1584.Geo
open LeapsInBounds.CoveringDesign CheckAll StarTable

theorem lower30_catalog_if (one : OneCatalog) (two : CatalogOf 1 catalogTwo) (three : FitsThree)
    (four : CatalogOf 3 catalogFour) (six : CatalogOf 5 catalogSix) : LowerBound 15 8 4 30 :=
  lower30_forced_if (first_of_catalog one) (otherTwo_of_catalog two) three
    (otherFour_of_catalog four) (otherSix_of_catalog six)

/-- Every outstanding premise is a finite search on a single side. -/
theorem lower30_five_if (one : passes 0 ClassOne.catalog) (two : passes 1 catalogTwo)
    (three : ∀ ts ∈ Search.roster, Search.pass ts = true)
    (four : passes 3 catalogFour) (six : passes 5 catalogSix) : LowerBound 15 8 4 30 :=
  lower30_catalog_if (of_pass shape1 one) (of_pass shape2 two) (fitsThree_of_search three)
    (of_pass shape4 four) (of_pass shape6 six)

#check lower30_catalog_if
#print axioms lower30_catalog_if
#check lower30_five_if
#print axioms lower30_five_if
end C1584.Geo

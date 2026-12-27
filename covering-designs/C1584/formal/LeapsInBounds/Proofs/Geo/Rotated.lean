import LeapsInBounds.Proofs.Geo.Rotation1
import LeapsInBounds.Proofs.Geo.Rotation4
import LeapsInBounds.Proofs.Geo.Rotation6
import LeapsInBounds.Proofs.Geo.FiveSearch
import LeapsInBounds.Proofs.C1584.Upper

/-! Reuse the marked-pair argument with the shorter lists of representatives. -/
namespace C1584.Geo
open LeapsInBounds.CoveringDesign CheckAll

theorem lower_of_rotations
    (one : allOK 0 StarTable.ClassOne.catalog Rotation1.todo)
    (two : allOK 1 catalogTwo list2)
    (three : FitsThree)
    (four : allOK 3 catalogFour Rotation4.todo)
    (six : allOK 5 catalogSix Rotation6.todo) : LowerBound 15 8 4 30 :=
  lower30_catalog_if (Rotation1.conclude one) (of_canonical shape2 stable2 (assemble cover2 two))
    three (Rotation4.conclude four) (Rotation6.conclude six)

theorem minimum_of_lower (lower : LowerBound 15 8 4 30) :
    IsLeast {n : Nat | ∃ B, IsCovering 15 8 4 B ∧ B.card = n} 30 := by
  refine ⟨⟨blocks,isCover,blockCount⟩,?_⟩
  rintro n ⟨B,c,rfl⟩
  exact lower B c

#check lower_of_rotations
#print axioms lower_of_rotations
#print axioms minimum_of_lower
end C1584.Geo

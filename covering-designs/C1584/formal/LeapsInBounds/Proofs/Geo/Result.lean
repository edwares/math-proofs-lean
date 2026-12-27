import LeapsInBounds.Proofs.Geo.Checkpoint

namespace C1584.Geo
open LeapsInBounds.CoveringDesign

theorem lower30 : LowerBound 15 8 4 30 := via_rotations

theorem upper30 : UpperBound 15 8 4 30 := C1584.upper

theorem exact30 : LowerBound 15 8 4 30 ∧ UpperBound 15 8 4 30 :=
  ⟨lower30, upper30⟩

theorem minimum30 : IsLeast {n : Nat | ∃ B, IsCovering 15 8 4 B ∧ B.card = n} 30 :=
  minimum_via_rotations

example : ∀ B : Finset (Finset (Fin 15)), IsCovering 15 8 4 B → 30 ≤ B.card :=
  lower30

example : ∃ B : Finset (Finset (Fin 15)), IsCovering 15 8 4 B ∧ B.card = 30 :=
  minimum30.1

#check lower30
#check upper30
#check exact30
#check minimum30
#print axioms lower30
#print axioms upper30
#print axioms exact30
#print axioms minimum30
end C1584.Geo

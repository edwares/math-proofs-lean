import LeapsInBounds.Statements.CoveringDesign

/- Independent comparison targets. This file imports only the trusted statement. -/
namespace C1584Expected
open LeapsInBounds.CoveringDesign

def both : Prop := LowerBound 15 8 4 30 ∧ UpperBound 15 8 4 30

def minimum : Prop :=
  IsLeast {n : Nat | ∃ B : Finset (Finset (Fin 15)), IsCovering 15 8 4 B ∧ B.card = n} 30

end C1584Expected

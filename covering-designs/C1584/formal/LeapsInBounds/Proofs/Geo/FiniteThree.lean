import LeapsInBounds.Proofs.Geo.Assignment
import LeapsInBounds.Proofs.Geo.Transfer
import LeapsInBounds.Proofs.Geo.Dominance
import LeapsInBounds.Proofs.Geo.Forced

/-! Reduction of FitsThree to a closed finite check. Neither the
classification of links nor the Python census is an assumption. -/
namespace C1584.Geo
open Search StarTable LeapsInBounds.CoveringDesign
set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

theorem private_of_search (all : ∀ ts ∈ roster, pass ts = true) : PrivateThree := by
  intro x y X r c side al
  obtain ⟨s,im,cover⟩ := assignment side al (all _ (onList side al))
  exact ⟨s,im,fitsPrivate_of_template cover⟩

theorem fitsThree_of_search (all : ∀ ts ∈ roster, pass ts = true) : FitsThree :=
  fitsThree_of_private (private_of_search all)

theorem lower30_search_if (one : First) (two : Other 1) (three : ∀ ts ∈ roster, pass ts = true)
    (four : Other 3) (six : Other 5) : LowerBound 15 8 4 30 :=
  lower30_forced_if one two (fitsThree_of_search three) four six

#check fitsThree_of_search
#print axioms fitsThree_of_search
#check lower30_search_if
#print axioms lower30_search_if
end C1584.Geo

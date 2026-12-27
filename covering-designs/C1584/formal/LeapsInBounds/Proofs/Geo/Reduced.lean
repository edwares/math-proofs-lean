import LeapsInBounds.Proofs.Geo.FiniteThree
import LeapsInBounds.Proofs.Geo.Ordered
import LeapsInBounds.Proofs.Geo.Nine
import LeapsInBounds.Proofs.Geo.Batch01

namespace C1584.Geo.Search
open Scan
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

theorem high : ∀ ts ∈ known, Solved ts := by
  have a : ∀ ts ∈ known, pass ts = true := by
    change ∀ ts ∈ [ten,nine 0,nine 1,nine 2,nine 3,nine 4,nine 5,nine 6,nine 7,nine 9,nine 10],
      pass ts = true
    simp only [List.forall_mem_cons,passTen,passNine0,passNine1,passNine2,passNine3,
      passNine4,passNine5,passNine6,passNine7,passNine9,passNine10,true_and]
    simp
  exact fun ts ht => of_pass (a ts ht)

def done (ms : List Nat) := ∀ m ∈ ms, Pruned.pass (trial m) = true

def todo (ms : List Nat) := reduced.filter fun ts => !(ms.map trial).contains ts
def pending (ms : List Nat) := ∀ ts ∈ todo ms, Pruned.pass ts = true

theorem merge {l r : List Nat} (a : done l) (b : done r) : done (l ++ r) := by
  intro m hm
  exact (List.mem_append.mp hm).elim (a m) (b m)

theorem pruned {ts : List Tag} (h : Pruned.pass ts = true) : Solved ts := by
  intro x y X r c side al e
  subst ts
  exact prunedAssignment side al h

theorem finish {ms : List Nat} (a : done ms) (b : pending ms) : ∀ ts ∈ roster, Solved ts := by
  apply normalize _ high
  intro ts ht
  apply pruned
  by_cases h : ts ∈ ms.map trial
  · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
    exact a m hm
  · exact b _ (List.mem_filter.mpr ⟨ht,by simp [h]⟩)

theorem left01 : (todo batch01).length = 156 := by decide +kernel

#print axioms high
#print axioms finish
end C1584.Geo.Search

namespace C1584.Geo
open Search StarTable LeapsInBounds.CoveringDesign
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem fitsThree_reduced {ms : List Nat} (a : done ms) (b : pending ms) : FitsThree := by
  apply fitsThree_of_private
  intro x y X r c side al
  obtain ⟨s,im,hc⟩ := finish a b _ (onList side al) _ _ _ _ _ side al rfl
  exact ⟨s,im,fitsPrivate_of_template hc⟩

theorem lower30_reduced_if (one : First) (two : Other 1) (three : pending batch01)
    (four : Other 3) (six : Other 5) : LowerBound 15 8 4 30 :=
  lower30_forced_if one two (fitsThree_reduced passed01 three) four six

#check lower30_reduced_if
#print axioms lower30_reduced_if
end C1584.Geo

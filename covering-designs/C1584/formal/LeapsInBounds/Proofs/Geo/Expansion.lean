import LeapsInBounds.Proofs.Geo.CatalogShape
import Mathlib.Data.Fintype.EquivFin

namespace C1584.StarTable
open Finset
set_option maxHeartbeats 2500000

theorem extendRow {r : Nat} {R : Finset (Fin 13)} (h : points r ⊆ R)
    (s : R.card = 7) (w : size13 r = 6 ∨ size13 r = 7) :
    ∃ v ∈ expand r, R ⊆ points v := by
  rcases w with w|w
  · have a : (R \ points r).card = 1 := by rw [card_sdiff_of_subset h,s,size_points,w]
    obtain ⟨j,hj⟩ := card_eq_one.mp a
    have m := (mem_sdiff.mp (show j ∈ R \ points r by simp [hj])).2
    have no : r.testBit j.val ≠ true := fun e => m (mem_filter.mpr ⟨mem_univ _,e⟩)
    refine ⟨r ||| 2^j.val,?_,?_⟩
    · unfold expand
      unfold size13 at w; rw [w,ite_eq_left (by decide : (6 == (6:Nat)) = true)]
      exact List.mem_map.mpr ⟨j.val,List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt,
        by simpa using no⟩,rfl⟩
    · intro i hi
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow]
      by_cases hit : r.testBit i.val = true
      · exact Or.inl hit
      have : i ∈ R \ points r := mem_sdiff.mpr ⟨hi,fun a => hit (mem_filter.mp a).2⟩
      rw [hj,mem_singleton] at this
      simp [this]
  · refine ⟨r,?_,(eq_of_subset_of_card_le h (by rw [size_points,s,w])).symm.subset⟩
    unfold expand
    unfold size13 at w; rw [w]
    simp

theorem toCatalog {b : Fin 13 → Nat} (sz : ∀ i, (actual b i).card = 7)
    (ok : recognizes b = true) : FromCatalog b := by
  obtain ⟨t,ht,w⟩ := recognized ok
  obtain ⟨len,d⟩ := shape t ht
  choose f sub using w
  have inc (j : Fin 8) : points (rowAt t j) ⊆ actual b (f j) :=
    fun q hq => mem_filter.mpr ⟨mem_univ _,sub j q (mem_filter.mp hq).2⟩
  have sep (i j : Fin 8) (s : Finset (Fin 13)) (size : s.card = 7)
      (hi : points (rowAt t i) ⊆ s) (hj : points (rowAt t j) ⊆ s) : i = j := by
    by_contra ne
    have big := (d i).2 j ne
    rw [← size_points] at big
    have eq : points (rowAt t i ||| rowAt t j) = points (rowAt t i) ∪ points (rowAt t j) := by
      ext; simp [points,Nat.testBit_or]
    rw [eq] at big
    exact (not_le.mpr big) ((card_le_card (union_subset hi hj)).trans size.le)
  have inj : Function.Injective f := fun i j e => sep i j _ (sz (f i)) (inc i) (e.symm ▸ inc j)
  have unique : Function.Injective (rowAt t) :=
    fun i j e => sep i j _ (sz (f i)) (inc i) (e ▸ inc i)
  choose v hv hv' using fun j => extendRow (inc j) (sz _) (d j).1
  let g := v ∘ Function.invFun (rowAt t)
  have eq (j : Fin 8) : g (rowAt t j) = v j := congrArg v (Function.leftInverse_invFun unique j)
  refine ⟨t,ht,g,?_,?_⟩
  · intro r hr
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hr
    let j : Fin 8 := ⟨n,by omega⟩
    have ej : rowAt t j = t[n] := by simp [rowAt,j,hn]
    rw [← ej,eq]
    exact hv j
  · intro i
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj i
    have hj : j.val < t.length := by omega
    have mem : rowAt t j ∈ t := by simp only [rowAt,List.getElem?_eq_getElem hj]; exact List.getElem_mem ..
    refine ⟨rowAt t j,mem,fun q hq => ?_⟩
    rw [eq]
    exact (mem_filter.mp (hv' j (show q ∈ actual b (f j) from
      mem_filter.mpr ⟨mem_univ _,hq⟩))).2

#print axioms toCatalog
end C1584.StarTable

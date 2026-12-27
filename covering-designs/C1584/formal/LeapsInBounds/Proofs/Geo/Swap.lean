import LeapsInBounds.Proofs.Geo.Assignment

/-! Each side may independently put low points first within every pair
of equal columns, provided the expansion is transported back afterwards. -/
namespace C1584.Geo.Search
open Scan StarTable
set_option maxHeartbeats 600000000
set_option maxRecDepth 65536

def flip (i : Nat) (j : Fin 13) : Fin 13 :=
  if j.val = i then ⟨(i+1)%13,by omega⟩ else if j.val = i+1 then ⟨i%13,by omega⟩ else j

def pairs : List Nat := [0,2,4]

theorem symmetry : ∀ i ∈ pairs, ∀ j : Fin 13,
    flip i (flip i j) = j ∧ traceCode 2 (flip i j) = traceCode 2 j := by decide +kernel

theorem stable : ∀ i ∈ pairs, ∀ t ∈ catalog,
    t.map (swapPair i) ∈ catalog ∧ ∀ r ∈ t,
    swapPair i (swapPair i r) = r ∧ ∀ w ∈ expand r,
    swapPair i w ∈ expand (swapPair i r) ∧ ∀ q : Fin 13,
      (swapPair i w).testBit q.val = w.testBit (flip i q).val := by decide +kernel

theorem unflip {i : Nat} (hi : i ∈ pairs) {b : Fin 13 → Nat}
    (h : FromCatalog (b ∘ flip i)) : FromCatalog b := by
  obtain ⟨t,ht,g,hg,sub⟩ := h
  have cl := stable i hi t ht
  refine ⟨_,cl.1,fun r => swapPair i (g (swapPair i r)),?_,?_⟩
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    obtain ⟨inv,ok⟩ := cl.2 r hr
    dsimp only
    rw [inv]
    exact (ok _ (hg _ hr)).1
  · intro k
    obtain ⟨r,hr,hq⟩ := sub k
    obtain ⟨inv,ok⟩ := cl.2 r hr
    refine ⟨_,List.mem_map_of_mem hr,fun q m => ?_⟩
    dsimp only
    rw [inv,(ok _ (hg _ hr)).2 q]
    apply hq
    rw [Function.comp_apply,(symmetry i hi q).1]
    exact m

#print axioms unflip
end C1584.Geo.Search

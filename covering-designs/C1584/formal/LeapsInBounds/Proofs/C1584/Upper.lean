module

public import LeapsInBounds.Statements.CoveringDesign
public import Mathlib.Data.Finset.Powerset

/-!
The 30 blocks of the La Jolla covering, with labels shifted down by one.
The kernel checks both the sizes and the finite coverage test.
-/

@[expose] public section

open Finset LeapsInBounds.CoveringDesign
namespace C1584
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def blocks : Finset (Finset (Fin 15)) :=
  {{0, 1, 2, 3, 4, 5, 6, 7},
   {0, 1, 2, 3, 5, 12, 13, 14},
   {0, 1, 2, 3, 8, 9, 10, 11},
   {0, 1, 2, 5, 6, 8, 11, 12},
   {0, 1, 4, 5, 8, 9, 12, 13},
   {0, 1, 4, 5, 10, 11, 13, 14},
   {0, 1, 6, 7, 8, 9, 11, 14},
   {0, 1, 6, 7, 10, 11, 12, 13},
   {0, 2, 3, 4, 5, 8, 9, 14},
   {0, 2, 3, 4, 6, 9, 11, 13},
   {0, 2, 4, 6, 8, 10, 12, 14},
   {0, 2, 5, 7, 8, 9, 10, 13},
   {0, 2, 5, 7, 9, 11, 12, 14},
   {0, 3, 4, 7, 8, 11, 12, 13},
   {0, 3, 4, 7, 9, 10, 13, 14},
   {0, 3, 5, 6, 8, 11, 13, 14},
   {0, 3, 5, 6, 9, 10, 12, 13},
   {1, 2, 4, 7, 8, 11, 13, 14},
   {1, 2, 4, 7, 9, 10, 12, 13},
   {1, 2, 5, 6, 9, 10, 13, 14},
   {1, 3, 4, 5, 6, 8, 10, 13},
   {1, 3, 4, 6, 9, 11, 12, 14},
   {1, 3, 5, 7, 8, 10, 12, 14},
   {1, 3, 5, 7, 9, 11, 12, 13},
   {2, 3, 4, 5, 10, 11, 12, 13},
   {2, 3, 6, 7, 8, 9, 12, 13},
   {2, 3, 6, 7, 10, 11, 13, 14},
   {2, 4, 5, 6, 7, 12, 13, 14},
   {2, 8, 9, 10, 11, 12, 13, 14},
   {4, 5, 6, 7, 8, 9, 10, 11}}

theorem blockCount : blocks.card = 30 := by decide +kernel

attribute [-instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype in
theorem blockSize : ∀ b ∈ blocks, b.card = 8 := by
  unfold blocks
  decide +kernel

/- Split the universal test into five disjoint cases to limit
the memory needed to replay a single kernel declaration. -/
attribute [-instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype in
private theorem part0 :
    ∀ T ∈ ((univ : Finset (Fin 15)).powersetCard 4).filter
      (fun q => 0 ∈ q), ∃ b ∈ blocks, T ⊆ b := by
  unfold blocks
  decide +kernel

attribute [-instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype in
private theorem part1 :
    ∀ T ∈ ((univ : Finset (Fin 15)).powersetCard 4).filter
      (fun q => 0 ∉ q ∧ 1 ∈ q), ∃ b ∈ blocks, T ⊆ b := by
  unfold blocks
  decide +kernel

attribute [-instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype in
private theorem part2 :
    ∀ T ∈ ((univ : Finset (Fin 15)).powersetCard 4).filter
      (fun q => 0 ∉ q ∧ 1 ∉ q ∧ 2 ∈ q), ∃ b ∈ blocks, T ⊆ b := by
  unfold blocks
  decide +kernel

attribute [-instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype in
private theorem part3 :
    ∀ T ∈ ((univ : Finset (Fin 15)).powersetCard 4).filter
      (fun q => 0 ∉ q ∧ 1 ∉ q ∧ 2 ∉ q ∧ 3 ∈ q), ∃ b ∈ blocks, T ⊆ b := by
  unfold blocks
  decide +kernel

attribute [-instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype in
private theorem part4 :
    ∀ T ∈ ((univ : Finset (Fin 15)).powersetCard 4).filter
      (fun q => 0 ∉ q ∧ 1 ∉ q ∧ 2 ∉ q ∧ 3 ∉ q), ∃ b ∈ blocks, T ⊆ b := by
  unfold blocks
  decide +kernel

theorem finiteCover :
    ∀ T ∈ (univ : Finset (Fin 15)).powersetCard 4, ∃ b ∈ blocks, T ⊆ b := by
  intro T ht
  by_cases h0 : 0 ∈ T
  · exact part0 T (mem_filter.mpr ⟨ht, h0⟩)
  by_cases h1 : 1 ∈ T
  · exact part1 T (mem_filter.mpr ⟨ht, ⟨h0, h1⟩⟩)
  by_cases h2 : 2 ∈ T
  · exact part2 T (mem_filter.mpr ⟨ht, ⟨h0, h1, h2⟩⟩)
  by_cases h3 : 3 ∈ T
  · exact part3 T (mem_filter.mpr ⟨ht, ⟨h0, h1, h2, h3⟩⟩)
  · exact part4 T (mem_filter.mpr ⟨ht, ⟨h0, h1, h2, h3⟩⟩)

theorem isCover : IsCovering 15 8 4 blocks := by
  refine ⟨blockSize, ?_⟩
  intro T hT
  exact finiteCover T (mem_powersetCard.mpr ⟨subset_univ _, hT⟩)

theorem upper : UpperBound 15 8 4 30 :=
  ⟨blocks, isCover, blockCount.le⟩

end C1584

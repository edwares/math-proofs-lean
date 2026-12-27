import LeapsInBounds.Proofs.Geo.GenericSym

namespace C1584.Geo.CheckAll
open StarTable

/-- Read a row in the coordinates given by a permutation. -/
def pullRow (q : Fin 13 → Fin 13) (r : Nat) : Nat :=
  unionBits (List.finRange 13) fun j =>
    if r.testBit (q j).val then 2^j.val else 0

/-- Row order is immaterial. Both inclusions ensure that all expanded
rows use a single target template, with a consistent choice for each row. -/
def CatalogSym (ts0 : List (List Nat)) (q qi : Fin 13 → Fin 13) : Prop :=
  ∀ t ∈ ts0,
    (∀ r ∈ t, pullRow q (pullRow qi r) = r ∧
      ∀ w ∈ expand r, pullRow qi w ∈ expand (pullRow qi r)) ∧
    ∃ t' ∈ ts0, (∀ r ∈ t, pullRow qi r ∈ t') ∧ ∀ s ∈ t', s ∈ t.map (pullRow qi)

instance (ts0 q qi) : Decidable (CatalogSym ts0 q qi) := by
  unfold CatalogSym
  infer_instance

theorem autoCatalog {ts0 : List (List Nat)} {q qi : Fin 13 → Fin 13}
    (inv : ∀ j, q (qi j) = j ∧ qi (q j) = j) (ok : CatalogSym ts0 q qi)
    (b : Fin 13 → Nat) (h : CatalogTest.Expands ts0 (b ∘ q)) :
    CatalogTest.Expands ts0 b := by
  obtain ⟨t,ht,g,hg,sub⟩ := h
  obtain ⟨row,t',ht',to',from'⟩ := ok t ht
  refine ⟨t',ht',fun s => pullRow qi (g (pullRow q s)),?_,?_⟩
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (from' s hs)
    dsimp only
    rw [(row r hr).1]
    exact (row r hr).2 _ (hg _ hr)
  · intro i
    obtain ⟨r,hr,inc⟩ := sub i
    refine ⟨_,to' r hr,fun j hj => ?_⟩
    dsimp only
    rw [(row r hr).1,pullRow,unionBit]
    refine ⟨j,List.mem_finRange j,?_⟩
    have bit := inc (qi j) (by rwa [Function.comp_apply,(inv j).1])
    rw [ite_eq_left bit,Nat.testBit_two_pow]
    simp

#print axioms autoCatalog
end C1584.Geo.CheckAll

import LeapsInBounds.Proofs.Geo.Swap
import LeapsInBounds.Proofs.Geo.Partition

namespace C1584.Geo.Search
open Scan StarTable Matrix Finset
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxHeartbeats 500000000
set_option maxRecDepth 65536

def need (i : Nat) (ts : List Tag) :=
  !(ts[i]?.getD (0,false)).2 && (ts[i+1]?.getD (0,false)).2

def twist (i : Nat) (ts : List Tag) :=
  if need i ts then (List.finRange 13).map fun j => ts[(flip i j).val]?.getD (0,false)
  else ts

def clean (ts : List Tag) := twist 4 (twist 2 (twist 0 ts))
def normal (ts : List Tag) := !(pairs.any fun i => need i ts)
def reduced := rest.filter normal

theorem norm : ∀ t ∈ roster, normal (clean t) = true := by decide +kernel
theorem size : reduced.length = 160 := by decide +kernel

variable {x y : Label} {X : Design} {r : I → Block} {c : Fin 13 → Label}

theorem alignFlip (al : Aligned 2 x y r c) {i : Nat} (hi : i ∈ pairs) :
    Aligned 2 x y r (c ∘ flip i) := by
  have perm : (List.finRange 13).Perm ((List.finRange 13).map (flip i)) :=
    (show ∀ a ∈ pairs, (List.finRange 13).Perm ((List.finRange 13).map (flip a)) by
      decide +kernel) i hi
  have re (f : Fin 13 → Label) : (List.range 13).map (extend f) = (List.finRange 13).map f := by
    rw [← show (List.finRange 13).map Fin.val = List.range 13 by decide,List.map_map]
    simp [Function.comp_def]
  constructor
  constructor
  · apply al.order.1.trans
    rw [re,re,← List.map_map]
    exact perm.map c
  · rw [← al.order.2]
    apply List.map_congr_left
    intro j hj
    let z : Fin 13 := ⟨j,List.mem_range.mp hj⟩
    change Packed.code r (extend (c ∘ flip i) z.val) = Packed.code r (extend c z.val)
    rw [extend_val,extend_val,Function.comp_apply,al.code,al.code,(symmetry i hi z).2]

theorem patternFlip (X : Design) (r : I → Block) (c : Fin 13 → Label) (i : Nat) :
    pattern X r (c ∘ flip i) =
    (List.finRange 13).map fun j => (pattern X r c)[(flip i j).val]?.getD (0,false) := by
  unfold pattern labels
  conv => lhs; rw [← show (List.finRange 13).map Fin.val = List.range 13 by decide,List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [List.getElem?_map,List.getElem?_range (flip i j).isLt,
    Option.map_some,Option.getD_some,Function.comp_apply,extend_val]

def Solved (ts : List Tag) :=
  ∀ x y X r c, Side x y X r → Aligned 2 x y r c → pattern X r c = ts →
    ∃ s : J → Block, univ.image s = X \ through X {y} ∧
      FromCatalog (fun j => privateCode s (c j))

theorem undo {i : Nat} (hi : i ∈ pairs) {ts : List Tag} (h : Solved (twist i ts)) :
    Solved ts := by
  unfold twist at h
  split at h
  · intro x y X r c side al e
    subst ts
    obtain ⟨s,im,hc⟩ := h _ _ _ _ _ side (alignFlip al hi) (patternFlip X r c i)
    exact ⟨s,im,unflip hi hc⟩
  · exact h

theorem of_pass {ts : List Tag} (h : pass ts = true) : Solved ts := by
  intro x y X r c side al e
  subst ts
  exact assignment side al h

theorem normalize (low : ∀ ts ∈ reduced, Solved ts) (high : ∀ ts ∈ known, Solved ts) :
    ∀ ts ∈ roster, Solved ts := by
  intro ts ht
  apply undo (i:=0) (by decide)
  apply undo (i:=2) (by decide)
  apply undo (i:=4) (by decide)
  change Solved (clean ts)
  intro x y X r c side al e
  have mem : clean ts ∈ roster := e ▸ onList side al
  cases h : atMostEight (clean ts) with
  | true =>
    have m : clean ts ∈ reduced := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem,h⟩,norm ts ht⟩
    exact low _ m _ _ _ _ _ side al e
  | false => exact high _ (covered _ mem h) _ _ _ _ _ side al e

#print axioms normalize
end C1584.Geo.Search

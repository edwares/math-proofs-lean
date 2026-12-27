import LeapsInBounds.Proofs.Geo.Deduction
import LeapsInBounds.Proofs.Geo.Ordered

namespace C1584.Geo.CheckAll
open Scan StarTable Matrix Finset Search
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxHeartbeats 500000000
set_option maxRecDepth 65536

/-- Symmetry of the marked trace and of the slot catalog. -/
def Stable (k : Fin 6) (ts0 : List (List Nat)) (i : Nat) : Prop :=
  (List.finRange 13).Perm ((List.finRange 13).map (flip i)) ∧
  (∀ j : Fin 13, flip i (flip i j) = j ∧ traceCode k (flip i j) = traceCode k j) ∧
  ∀ t ∈ ts0, t.map (swapPair i) ∈ ts0 ∧ ∀ r ∈ t,
    swapPair i (swapPair i r) = r ∧ ∀ w ∈ expand r,
    swapPair i w ∈ expand (swapPair i r) ∧ ∀ q : Fin 13,
      (swapPair i w).testBit q.val = w.testBit (flip i q).val

instance (k ts0 i) : Decidable (Stable k ts0 i) := by unfold Stable; infer_instance

variable {x y : Label} {X : Design} {r : I → Block} {c : Fin 13 → Label}
variable {k : Fin 6} {ts0 : List (List Nat)}

theorem unflip {i : Nat} (hi : Stable k ts0 i) {b : Fin 13 → Nat}
    (h : CatalogTest.Expands ts0 (b ∘ flip i)) : CatalogTest.Expands ts0 b := by
  obtain ⟨t,ht,g,hg,sub⟩ := h
  have cl := hi.2.2 t ht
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
    rw [Function.comp_apply,(hi.2.1 q).1]
    exact m

theorem alignFlip (al : Aligned k x y r c) {i : Nat} (hi : Stable k ts0 i) :
    Aligned k x y r (c ∘ flip i) := by
  have perm := hi.1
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
    rw [extend_val,extend_val,Function.comp_apply,al.code,al.code,(hi.2.1 z).2]

def Solved (k : Fin 6) (ts0 : List (List Nat)) (ts : List Tag) :=
  ∀ x y X r c, Side x y X r → Aligned k x y r c → pattern X r c = ts →
    ∃ s : J → Block, univ.image s = X \ through X {y} ∧
      CatalogTest.Expands ts0 (fun j => privateCode s (c j))

theorem undo {i : Nat} (hi : Stable k ts0 i) {ts : List Tag} (h : Solved k ts0 (twist i ts)) :
    Solved k ts0 ts := by
  unfold twist at h
  split at h
  · intro x y X r c side al e
    subst ts
    obtain ⟨s,im,hc⟩ := h _ _ _ _ _ side (alignFlip al hi) (patternFlip X r c i)
    exact ⟨s,im,unflip hi hc⟩
  · exact h


def canonicalRoster (k : Fin 6) (p : List Nat) :=
  ((roster k).map fun t => p.foldr twist t).eraseDups

def canonicalPass (k : Fin 6) (ts0 : List (List Nat)) (p : List Nat) : Prop :=
  ∀ t ∈ canonicalRoster k p, passWith Pruned.test ts0 t = true

theorem of_canonical (shape : Recognition.Shape ts0) {p : List Nat}
    (stable : ∀ i ∈ p, Stable k ts0 i) (all : canonicalPass k ts0 p) : CatalogOf k ts0 := by
  have reduce (t : List Tag) (q : List Nat) (good : ∀ i ∈ q, Stable k ts0 i)
      (h : Solved k ts0 (q.foldr twist t)) : Solved k ts0 t := by
    induction q with
    | nil => exact h
    | cons i q ih =>
      exact ih (fun j hj => good _ (List.mem_cons_of_mem _ hj))
        (undo (good i (by simp)) h)
  intro x y X r c side al
  refine reduce (pattern X r c) p stable ?_ _ _ _ _ _ side al rfl
  have h := all _ (List.mem_eraseDups.mpr (List.mem_map_of_mem
    (f:=fun t => p.foldr twist t) (onList side al)))
  intro a b A v f m e eq
  rw [← eq] at h
  exact assignmentWith shape Pruned.test Pruned.initial m e h

#print axioms of_canonical
end C1584.Geo.CheckAll

import LeapsInBounds.Proofs.Geo.GenericSym

/-! Transport side solutions along simultaneous permutations of the
shared rows and the thirteen columns. Only the low flags move in a tag
list since the permuted shared masks are back in the prescribed order. -/
namespace C1584.Geo.CheckAll
open Scan StarTable Finset Search
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def GoodPerm (k : Fin 6) (p : I → I) (q qi : Fin 13 → Fin 13) : Prop :=
  CommonSym k p q ∧ ∀ i, q (qi i) = i ∧ qi (q i) = i

instance (k p q qi) : Decidable (GoodPerm k p q qi) := by unfold GoodPerm; infer_instance

def move (k : Fin 6) (q : Fin 13 → Fin 13) (ts : List Tag) :=
  (List.finRange 13).map fun j => (traceCode k j, (ts[(q j).val]?.getD (0,false)).2)

variable {k : Fin 6} {ts0 : List (List Nat)} {p : I → I} {q qi : Fin 13 → Fin 13}
variable {x y : Label} {X : Design} {r : I → Block} {c : Fin 13 → Label}

theorem GoodPerm.side (perm : GoodPerm k p q qi) (h : Side x y X r) : Side x y X (r ∘ p) := by
  have surj : Function.Surjective p := by
    intro i
    obtain ⟨j,_,e⟩ := mem_image.mp (show i ∈ univ.image p by rw [perm.1.1]; exact mem_univ _)
    exact ⟨j,e⟩
  have bij := (Fintype.bijective_iff_surjective_and_card p).mpr ⟨surj,rfl⟩
  exact ⟨h.link,h.diff,h.inj.comp bij.1,
    by rw [← image_image,perm.1.1,h.im]⟩

theorem GoodPerm.align (perm : GoodPerm k p q qi) (e : Aligned k x y r c) :
    Aligned k x y (r ∘ p) (c ∘ q) := by
  have order (f : Ctr → Label) : (List.range 13).map (extend f) = (List.finRange 13).map f := by
    rw [← show (List.finRange 13).map Fin.val = List.range 13 by decide,List.map_map]
    simp [Function.comp_def]
  have left : Function.LeftInverse qi q := fun i => (perm.2 i).2
  have cv : (List.finRange 13).Perm ((List.finRange 13).map q) := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_finRange _) ((List.nodup_finRange _).map left.injective)]
    intro i
    exact ⟨fun _ => List.mem_map.mpr ⟨qi i,List.mem_finRange _,(perm.2 i).1⟩,
      fun _ => List.mem_finRange _⟩
  constructor
  constructor
  · apply e.order.1.trans
    rw [order,order,← List.map_map]
    exact cv.map c
  · rw [← e.order.2]
    apply List.map_congr_left
    intro j hj
    let i : Ctr := ⟨j,List.mem_range.mp hj⟩
    have eq : Packed.column (r ∘ p) (c (q i)) = Packed.column r (c i) := by
      ext m
      rw [Packed.mem_column,Packed.mem_column,Function.comp_apply,← e.bit,← e.bit,perm.1.2.2]
    simp only [extend,dite_eq_left (List.mem_range.mp hj),Function.comp_apply]
    exact congrArg Packed.encode eq

theorem GoodPerm.pattern (perm : GoodPerm k p q qi) (e : Aligned k x y r c) (X : Design) :
    Search.pattern X (r ∘ p) (c ∘ q) = move k q (Search.pattern X r c) := by
  unfold Search.pattern labels move
  conv => lhs; rw [← show (List.finRange 13).map Fin.val = List.range 13 by decide,List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [List.getElem?_map,List.getElem?_range (q j).isLt,
    Option.map_some,Option.getD_some,Function.comp_apply,extend_val,tag]
  exact Prod.ext ((perm.align e).code j) rfl

theorem autoUndo {ts : List Tag} (perm : GoodPerm k p q qi)
    (back : ∀ b, CatalogTest.Expands ts0 (b ∘ q) → CatalogTest.Expands ts0 b)
    (h : Solved k ts0 (move k q ts)) : Solved k ts0 ts := by
  intro x y X r c side al e
  subst ts
  obtain ⟨s,im,hc⟩ := h _ _ _ _ _ (perm.side side) (perm.align al) (perm.pattern al X)
  exact ⟨s,im,back (fun j => Matrix.privateCode s (c j)) hc⟩

theorem solved_of_pass {t : List Tag} (shape : Recognition.Shape ts0)
    (h : passWith Pruned.test ts0 t = true) : Solved k ts0 t := by
  intro x y X r c side al e
  subst t
  exact assignmentWith shape Pruned.test Pruned.initial side al h

theorem undoMany {p : List Nat} {t : List Tag} (stable : ∀ i ∈ p, Stable k ts0 i)
    (h : Solved k ts0 (p.foldr twist t)) : Solved k ts0 t := by
  induction p with
  | nil => exact h
  | cons i p ih =>
    exact ih (fun j hj => stable _ (List.mem_cons_of_mem _ hj))
      (undo (stable i (by simp)) h)

theorem of_solved {p : List Nat} (stable : ∀ i ∈ p, Stable k ts0 i)
    (all : ∀ t ∈ canonicalRoster k p, Solved k ts0 t) : CatalogOf k ts0 := by
  intro x y X r c side al
  have h := all _ (List.mem_eraseDups.mpr (List.mem_map_of_mem
    (f:=fun t => p.foldr twist t) (onList side al)))
  exact undoMany stable h _ _ _ _ _ side al rfl

#print axioms autoUndo
#print axioms solved_of_pass
#print axioms of_solved
end C1584.Geo.CheckAll

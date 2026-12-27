import LeapsInBounds.Proofs.Geo.Pruned
import LeapsInBounds.Proofs.Geo.Expansion
import LeapsInBounds.Proofs.Geo.Relabel
import LeapsInBounds.Proofs.C1584.Realize
import LeapsInBounds.Proofs.C1584.Moves

/-! Specialize the Kernel 03 labelled search to the smaller template test.
The same proof applies when no uniqueness of the marked columns is known. -/
namespace C1584.Geo.Search
open Finset Packed Matrix Scan
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384

def roster := (splits (representatives 2)).filter fun ts =>
  decide ((ts.filter fun t => !t.2).length ≤ 7)

theorem split_mem (ts : List Tag) (h : ∀ t ∈ ts, t.2 = true → wt t.1 = 3) :
    ts ∈ splits (ts.map Prod.fst) := by
  induction ts with
  | nil => simp [splits]
  | cons t ts ih =>
    have a := ih fun u hu => h u (List.mem_cons_of_mem t hu)
    rw [List.map_cons,splits]
    obtain ⟨z,b⟩ := t
    cases b
    · have m := List.mem_map_of_mem (f := fun u => (z,false)::u) a
      split
      · exact List.mem_append_left _ m
      · exact m
    · simp only [h _ (List.mem_cons_self ..) rfl,beq_self_eq_true,ite_true]
      exact List.mem_append_right _ (List.mem_map_of_mem (f := fun u => (z,true)::u) a)


variable {x y : Label} {X : Design} {r : I → Block} {c : Fin 13 → Label}

def pattern (X : Design) (r : I → Block) (c : Fin 13 → Label) :=
  labels.map fun i => tag X r (extend c i)

theorem onList (h : Side x y X r) (al : Aligned 2 x y r c) :
    pattern X r c ∈ roster := by
  let ts := pattern X r c
  have pe := al.order.1
  have tags : ts.map Prod.fst = representatives 2 := by
    rw [← al.order.2]
    unfold ts pattern
    rw [List.map_map]
    rfl
  refine List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩
  · rw [← tags]
    apply split_mem
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    intro yes
    exact h.low (mem_toList.mp (pe.mem_iff.mpr (List.mem_map_of_mem hi))) (of_decide_eq_true yes)
  · have p : ((field x y).toList.map (tag X r)).Perm (pattern X r c) := by
      simpa only [List.map_map,Function.comp_def,pattern,labels] using pe.map (tag X r)
    rw [← (p.filter _).length_eq,List.filter_map,List.length_map,
      ← List.toFinset_card_of_nodup (List.Nodup.filter _ (nodup_toList _)),
      List.toFinset_filter,toList_toFinset]
    simpa [Function.comp_def,tag] using h.budgetOK

def passWith (run : (List Item → Bool) → List Tag → Bool) (ts : List Tag) :=
  let o := order ts
  run (leaf o) (o.map fun j => ts[j]?.getD (0,false))

theorem assignmentWith (run : (List Item → Bool) → List Tag → Bool)
    (sound : ∀ {done : List Item → Bool} {xs : List Item}, Legal [] xs → xs.length = 13 →
      budget (xs.map Prod.fst) = supply xs → Pruned.Holds xs →
      run done (xs.map Prod.fst) = true → done xs = true)
    (h : Side x y X r) (al : Aligned 2 x y r c)
    (ok : passWith run (pattern X r c) = true) :
    ∃ s : J → Block, univ.image s = X \ through X {y} ∧
      StarTable.FromCatalog (fun j => privateCode s (c j)) := by
  let e := extend c
  have pe : (field x y).toList.Perm (labels.map e) := al.order.1
  let ts := labels.map fun i => tag X r (e i)
  have po : (order ts).Perm labels := List.perm_insertionSort _ _
  change run (leaf (order ts)) ((order ts).map fun j => ts[j]?.getD (0,false)) = true at ok
  generalize order ts = o at po ok
  let L := o.map e
  have perm : (field x y).toList.Perm L := pe.trans (po.map e).symm
  have nd := perm.nodup (nodup_toList _)
  have mem {i : Label} : i ∈ L ↔ i ∈ field x y := perm.mem_iff.symm.trans mem_toList
  have count : (X \ through X {y}).card = 8 := by
    rw [card_sdiff_of_subset (show through X {y} ⊆ X from filter_subset _ _),
      h.link.count,show (through X {y}).card = 7 from h.seven]
  obtain ⟨s,inj,im,ord⟩ := canonical count L (tag X r)
  have a : Fill x y X r s := ⟨h,inj,im⟩
  let xs : List Item := L.map (entry X r s)
  have legal : Legal [] xs := by
    refine ⟨?_,?_,?_,?_,ord⟩
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact a.good (mem.mp hj)
    · intro n hn
      have w := (privateValid h.link h.diff h.im im (word r s s) leftCol
        (fun _ => rfl) (fun _ => rfl)).2.1 n hn
      rw [List.nil_append,← ((show ((field x y).toList.map (entry X r s)).Perm xs from
        perm.map _).filter _).length_eq]
      rw [List.filter_map,List.length_map] at w ⊢
      exact w
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (fun hi hj ne => a.pair (mem.mp hi) (mem.mp hj) ne) nd
    · rw [List.nil_append]
      intro i mi j mj k mk
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mj
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mk
      exact a.cover (mem.mp hi) (mem.mp hj) (mem.mp hk)
  have len : xs.length = 13 := by
    rw [show xs = L.map (entry X r s) from rfl,List.length_map,← perm.length_eq,
      length_toList,fieldCard h.diff]
  have total : (xs.map fun i => Scan.wt i.1.1 + Scan.wt i.2).sum = 98 := by
    have sum := h.degreeSum
    rw [← toList_toFinset (field x y), List.sum_toFinset _ (nodup_toList _),
        (perm.map (degree X)).sum_eq] at sum
    simpa only [xs,List.map_map,Function.comp_def,entry,tag,a.point] using sum
  rw [tally xs legal.ht,len] at total
  have tags : xs.map Prod.fst = o.map fun j => ts[j]?.getD (0,false) := by
    simp only [xs,L,List.map_map]
    apply List.map_congr_left
    intro i hi
    have lt : i < 13 := List.mem_range.mp (po.mem_iff.mp hi)
    simp only [ts,List.getElem?_map,labels,List.getElem?_range lt]
    rfl
  have pass' : run (leaf o) (xs.map Prod.fst) = true := by rw [tags]; exact ok
  have tr : Pruned.Holds xs := by
    intro i mi
    refine ⟨(legal.ht _ mi).1,?_⟩
    intro j mj k mk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mk
    exact a.traceOK (mem.mp hi) (mem.mp hj) (mem.mp hk)
  have result := sound legal len (by unfold budget; omega) tr pass'
  refine ⟨s,im,StarTable.toCatalog ?_ ?_⟩
  · intro i
    have w := (privateValid h.link h.diff h.im im (word r s s) leftCol
      (fun _ => rfl) (fun _ => rfl)).2.1 i.val (List.mem_range.mpr i.isLt)
    rw [countList,← al.image,filter_image,card_image_of_injective _ al.inj] at w
    exact w
  · have eq : restore o xs = (fun j : Fin 13 => privateCode s (c j)) := by
      simp only [xs,L,List.map_map,restore_eq o po,Function.comp_apply,entry,e,extend_val]
    rw [← eq]
    exact result

theorem assignment (h : Side x y X r) (al : Aligned 2 x y r c)
    (ok : pass (pattern X r c) = true) :
    ∃ s : J → Block, univ.image s = X \ through X {y} ∧
      StarTable.FromCatalog (fun j => privateCode s (c j)) := by
  exact assignmentWith test (fun h l e _ => initial h l e) h al ok

theorem prunedAssignment (h : Side x y X r) (al : Aligned 2 x y r c)
    (ok : Pruned.pass (pattern X r c) = true) :
    ∃ s : J → Block, univ.image s = X \ through X {y} ∧
      StarTable.FromCatalog (fun j => privateCode s (c j)) := by
  exact assignmentWith Pruned.test Pruned.initial h al ok

#print axioms prunedAssignment
#print axioms onList
#print axioms assignment
end C1584.Geo.Search

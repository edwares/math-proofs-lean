import LeapsInBounds.Proofs.Geo.StarTest
import LeapsInBounds.Proofs.Geo.Assignment
import LeapsInBounds.Proofs.Geo.Pruned

/-! Uniform version of the Class Three recognition argument. -/
namespace C1584.Geo.Recognition
open StarTable Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

variable (ts0 : List (List Nat))

def Shape : Prop := ∀ t ∈ ts0, t.length = 8 ∧ ∀ i : Fin 8,
    (size13 (rowAt t i) = 6 ∨ size13 (rowAt t i) = 7) ∧
    ∀ j : Fin 8, i ≠ j → 7 < size13 (rowAt t i ||| rowAt t j)

instance : Decidable (Shape ts0) := by unfold Shape; infer_instance

def background (q : Nat) := pack64 (columnFree q) ts0

def contain (b : Fin 13 → Nat) :=
  (List.finRange 13).foldr (fun q m =>
    m &&& (background ts0 q.val ||| tile 8 (ts0.length * 8) (b q))) (ones (ts0.length*64))

def compatible (b : Fin 13 → Nat) :=
  let x := anyByte (contain ts0 b)
  (List.range 8).foldr (fun j m => m &&& (x >>> (8*j)))
    (pack64 (fun _ => 1) ts0)

def recognizes (b : Fin 13 → Nat) := compatible ts0 b != 0

theorem recognized {b : Fin 13 → Nat} (ok : recognizes ts0 b = true) :
    ∃ t ∈ ts0, ∀ j : Fin 8, ∃ i : Fin 8, ∀ q : Fin 13,
      (t[j.val]?.getD 0).testBit q.val = true → (b q).testBit i.val = true := by
  have ex : ∃ n, (compatible ts0 b).testBit n = true := by
    by_contra! bad
    exact (bne_iff_ne.mp ok) (Nat.eq_of_testBit_eq fun i => by simp [bad])
  obtain ⟨n,hn⟩ := ex
  unfold compatible at hn
  obtain ⟨hx,hr⟩ := (andBit ..).mp hn
  obtain ⟨k,hk,rfl⟩ := index64 hx
  let t := ts0[k]
  have ht : ts0[k]? = some t := List.getElem?_eq_getElem hk
  refine ⟨t,List.mem_of_getElem? ht,fun j => ?_⟩
  have h := hr j.val (List.mem_range.mpr j.isLt)
  rw [Nat.testBit_shiftRight,anyByte,unionBit] at h
  obtain ⟨i,hi,v⟩ := h
  have il := List.mem_range.mp hi
  refine ⟨⟨i,il⟩,fun q hq => ?_⟩
  rw [Nat.testBit_shiftRight,contain,andBit] at v
  have w := v.2 q (by simp)
  rw [show i + (8*j.val + 64*k) = 64*k + (8*j.val+i) by omega,Nat.testBit_or,Bool.or_eq_true,background,read64 ht (by omega),
    bit_tile (by decide : 0 < 8) (by omega),
    show (64*k + (8*j.val + i)) % 8 = i by omega] at w
  exact w.resolve_left fun z => free il j.isLt z hq

theorem toCatalog (shape : Shape ts0) {b : Fin 13 → Nat} (sz : ∀ i, (actual b i).card = 7)
    (ok : recognizes ts0 b = true) : CatalogTest.Expands ts0 b := by
  obtain ⟨t,ht,w⟩ := recognized ts0 ok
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


end C1584.Geo.Recognition

namespace C1584.Geo.CheckAll
open Finset Packed Matrix Scan Search
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384

def roster (k : Fin 6) := (splits (representatives k)).filter fun ts =>
  decide ((ts.filter fun t => !t.2).length ≤ 7)

def leaf (ts0 : List (List Nat)) (o : List Nat) (xs : List Item) :=
  Recognition.recognizes ts0 (restore o xs)

def passWith (run : (List Item → Bool) → List Tag → Bool) (ts0 : List (List Nat)) (ts : List Tag) :=
  let o := order ts
  run (leaf ts0 o) (o.map fun j => ts[j]?.getD (0,false))

variable {x y : Label} {X : Design} {r : I → Block} {c : Fin 13 → Label}
variable {k : Fin 6} {ts0 : List (List Nat)}

theorem onList (h : Side x y X r) (al : Aligned k x y r c) :
    pattern X r c ∈ roster k := by
  let ts := pattern X r c
  have pe := al.order.1
  have tags : ts.map Prod.fst = representatives k := by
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

theorem assignmentWith (shape : Recognition.Shape ts0) (run : (List Item → Bool) → List Tag → Bool)
    (sound : ∀ {done : List Item → Bool} {xs : List Item}, Legal [] xs → xs.length = 13 →
      budget (xs.map Prod.fst) = supply xs → Pruned.Holds xs →
      run done (xs.map Prod.fst) = true → done xs = true)
    (h : Side x y X r) (al : Aligned k x y r c)
    (ok : passWith run ts0 (pattern X r c) = true) :
    ∃ s : J → Block, univ.image s = X \ through X {y} ∧
      StarTable.CatalogTest.Expands ts0 (fun j => privateCode s (c j)) := by
  let e := extend c
  have pe : (field x y).toList.Perm (labels.map e) := al.order.1
  let ts := labels.map fun i => tag X r (e i)
  have po : (order ts).Perm labels := List.perm_insertionSort _ _
  change run (leaf ts0 (order ts)) ((order ts).map fun j => ts[j]?.getD (0,false)) = true at ok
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
  have pass' : run (leaf ts0 o) (xs.map Prod.fst) = true := by rw [tags]; exact ok
  have tr : Pruned.Holds xs := by
    intro i mi
    refine ⟨(legal.ht _ mi).1,?_⟩
    intro j mj k mk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mk
    exact a.traceOK (mem.mp hi) (mem.mp hj) (mem.mp hk)
  have result := sound legal len (by unfold budget; omega) tr pass'
  refine ⟨s,im,Recognition.toCatalog ts0 shape ?_ ?_⟩
  · intro i
    have w := (privateValid h.link h.diff h.im im (word r s s) leftCol
      (fun _ => rfl) (fun _ => rfl)).2.1 i.val (List.mem_range.mpr i.isLt)
    rw [countList,← al.image,filter_image,card_image_of_injective _ al.inj] at w
    exact w
  · have eq : restore o xs = (fun j : Fin 13 => privateCode s (c j)) := by
      simp only [xs,L,List.map_map,restore_eq o po,Function.comp_apply,entry,e,extend_val]
    rw [← eq]
    exact result


def passes (k : Fin 6) (ts0 : List (List Nat)) : Prop :=
  ∀ ts ∈ roster k, passWith Pruned.test ts0 ts = true

theorem of_pass (shape : Recognition.Shape ts0) (all : passes k ts0) : CatalogOf k ts0 :=
  fun _ _ _ _ _ h a => assignmentWith shape Pruned.test Pruned.initial h a (all _ (onList h a))

#print axioms of_pass
end C1584.Geo.CheckAll

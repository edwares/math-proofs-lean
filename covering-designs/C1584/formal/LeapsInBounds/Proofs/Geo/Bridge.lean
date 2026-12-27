import LeapsInBounds.Proofs.C1584.Fifth
import LeapsInBounds.Proofs.Geo.Planes

/-! Retain the existing seven-row classification, two-low-point theorem
    and fifth-class exclusion. Pass each actual fifteen-row point link
    through those results to obtain its binary plane coordinates. -/

open Finset
open LeapsInBounds.Proofs.CoveringDesignSeven (I Col decode)
namespace C1584.LowCode

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

/-- The seven lines in the coordinate system of Packed.representatives. -/
def lines : List Col := [7,25,42,52,76,82,97].map decode

lemma low_traces : ∀ k : Fin 6, k ≠ 4 → ∀ a ∈ Packed.cols k,
    a.card = 3 → a ∈ lines := by decide +kernel

lemma meet_lines : ∀ a ∈ lines, ∀ b ∈ lines,
    (a ∩ b).card = 1 ∨ (a ∩ b).card = 3 := by decide +kernel

variable {x y z t : Label} {X : Design}

/-- A support in a finite enumeration of the rows. -/
def support {n : ℕ} (R : Fin n → Block) (p : Label) :=
  univ.filter fun i => p ∈ R i

lemma image_support {n : ℕ} {R : Fin n → Block} (im : univ.image R = X)
    (p : Label) : (support R p).image R = through X {p} := by
  ext b
  rw [← im]
  simp only [support,through,mem_filter,mem_image,mem_univ,true_and,singleton_subset_iff]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨⟨i,rfl⟩,h⟩
  · rintro ⟨⟨i,rfl⟩,h⟩
    exact ⟨i,h,rfl⟩

lemma trace_mem {r : I → Block} {k : Fin 6} (side : Scan.Side x y X r)
    (table : (field x y).val.map (Packed.column r) = ↑(Packed.cols k))
    (ne : k ≠ 4) (zx : z ≠ x) (zy : z ≠ y) (dz : degree X z = 7) :
    Packed.column r z ∈ lines := by
  have hz : z ∈ field x y := by simp [field,zx,zy]
  have mem : Packed.column r z ∈ Packed.cols k := by
    have a : Packed.column r z ∈ (field x y).val.map (Packed.column r) :=
      Multiset.mem_map.mpr ⟨z,hz,rfl⟩
    rwa [table,Multiset.mem_coe] at a
  apply low_traces k ne _ mem
  rw [Packed.colSize side.inj side.im, degree, shared]
  exact Packed.tight x X side.link y z side.diff.symm zx zy.symm side.seven dz

/-- Three distinct low points occur in either one or three common rows. -/
theorem link_triple (h : Link x X) (yx : y ≠ x) (zx : z ≠ x) (tx : t ≠ x)
    (yz : y ≠ z) (yt : y ≠ t) (_zt : z ≠ t)
    (dy : degree X y = 7) (dz : degree X z = 7) (dt : degree X t = 7) :
    let m := (through X {y} ∩ through X {z} ∩ through X {t}).card
    m = 1 ∨ m = 3 := by
  obtain ⟨k,r,inj,im,table⟩ := Packed.markedClass h yx.symm dy
  have side : Scan.Side x y X r := ⟨h,yx.symm,inj,im⟩
  have ne : k ≠ 4 := by rintro rfl; exact Scan.noFifth side table
  have hz := trace_mem side table ne zx yz.symm dz
  have ht := trace_mem side table ne tx yt.symm dt
  have hm := meet_lines _ hz _ ht
  have he : ((Packed.column r z ∩ Packed.column r t).image r) =
      through X {y} ∩ through X {z} ∩ through X {t} := by
    change ((support r z ∩ support r t).image r) = _
    rw [image_inter _ _ inj,image_support im,image_support im]
    ext b
    simp only [through,mem_inter,mem_filter,singleton_subset_iff]
    tauto
  rw [← card_image_of_injective _ inj,he] at hm
  exact hm

/-- R indexes every original row. P indexes all labels except the center x. -/
structure Indexing (x : Label) (X : Design) (R : Row → Block) (P : Point → Label) : Prop where
  injR : Function.Injective R
  rows : univ.image R = X
  injP : Function.Injective P
  labels : univ.image P = univ.erase x

lemma index_link (h : Link x X) : ∃ R P, Indexing x X R P := by
  let Y := (univ : Block).erase x
  have hy : Y.card = 14 := by
    rw [show Y = (univ : Block).erase x from rfl,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]
  let er := (equivFinOfCardEq h.count).symm
  let ep := (equivFinOfCardEq hy).symm
  refine ⟨fun i => (er i).val, fun p => (ep p).val, Subtype.val_injective.comp er.injective,
    ?_,Subtype.val_injective.comp ep.injective,?_⟩
  · ext b
    constructor
    · intro hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      exact (er i).property
    · intro hb
      obtain ⟨i,hi⟩ := er.surjective ⟨b,hb⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  · ext a
    constructor
    · intro ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact (ep i).property
    · intro ha
      obtain ⟨i,hi⟩ := ep.surjective ⟨a,ha⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩

variable {R : Row → Block} {P : Point → Label}

def columns (R : Row → Block) (P : Point → Label) (i : Point) : Word := support R (P i)

lemma Indexing.ne (e : Indexing x X R P) (i : Point) : P i ≠ x := by
  have hm : P i ∈ univ.image P := mem_image_of_mem _ (mem_univ i)
  rw [e.labels] at hm
  exact (mem_erase.mp hm).1

lemma Indexing.size (e : Indexing x X R P) (i : Point) :
    (columns R P i).card = degree X (P i) := by
  rw [columns,← card_image_of_injective _ e.injR,image_support e.rows]

lemma Indexing.row (e : Indexing x X R P) (h : Link x X) (r : Row) :
    (univ.filter fun p => r ∈ columns R P p).card = 7 := by
  have hb : R r ∈ X := e.rows ▸ mem_image_of_mem R (mem_univ r)
  obtain ⟨h8,hx⟩ := h.rows _ hb
  have hi : (univ.filter fun p => r ∈ columns R P p).image P = (R r).erase x := by
    have hh : (univ.image P).filter (fun i => i ∈ R r) = (R r).erase x := by
      rw [e.labels]
      ext a
      simp
    rw [filter_image] at hh
    simpa only [columns,support,mem_filter,mem_univ,true_and] using hh
  rw [← card_image_of_injective _ e.injP,hi,card_erase_of_mem hx,h8]

theorem Indexing.marked (e : Indexing x X R P) (h : Link x X) :
    Marked (columns R P) := by
  have deg : ∀ i ∈ low (columns R P), degree X (P i) = 7 :=
    fun i hi => (e.size i).symm.trans (low_iff.mp hi)
  refine ⟨e.row h,?_,?_,?_⟩
  · intro i
    rw [e.size i]
    exact Scan.floor7 h (e.ne i).symm
  · intro i hi j hj ij
    rw [columns,columns,← card_image_of_injective _ e.injR,image_inter _ _ e.injR,
      image_support e.rows,image_support e.rows,common]
    exact Packed.tight x X h _ _ (e.ne i) (e.ne j) (e.injP.ne ij) (deg i hi) (deg j hj)
  · intro i hi j hj u hu ij iu ju
    have eq : (columns R P i ∩ columns R P j ∩ columns R P u).card =
        (through X {P i} ∩ through X {P j} ∩ through X {P u}).card := by
      unfold columns
      rw [← card_image_of_injective _ e.injR,image_inter _ _ e.injR,
        image_inter _ _ e.injR,image_support e.rows,image_support e.rows,image_support e.rows]
    rw [eq]
    exact link_triple h (e.ne i) (e.ne j) (e.ne u) (e.injP.ne ij)
      (e.injP.ne iu) (e.injP.ne ju) (deg i hi) (deg j hj) (deg u hu)

lemma Indexing.pairs (e : Indexing x X R P) (h : Link x X)
    (i j : Point) (ij : i ≠ j) :
    3 ≤ (columns R P i ∩ columns R P j).card := by
  have mem : P j ∈ field x (P i) := by simp [field,e.ne j,(e.injP.ne ij).symm]
  have lo := markedMin h (e.ne i).symm mem
  rw [degree,shared] at lo
  rw [columns,columns,← card_image_of_injective _ e.injR,image_inter _ _ e.injR,
    image_support e.rows,image_support e.rows,common]
  exact lo

lemma Indexing.triples (e : Indexing x X R P) (h : Link x X)
    (i j u : Point) (ij : i ≠ j) (iu : i ≠ u) (ju : j ≠ u) :
    (columns R P i ∩ columns R P j ∩ columns R P u).Nonempty := by
  have hj : P j ∈ field x (P i) := by simp [field,e.ne j,(e.injP.ne ij).symm]
  have hu : P u ∈ field x (P i) := by simp [field,e.ne u,(e.injP.ne iu).symm]
  obtain ⟨b,hb,bj,bu⟩ := markedPair h (e.ne i).symm hj hu (e.injP.ne ju)
  obtain ⟨hb,bi⟩ := mem_filter.mp hb
  rw [← e.rows] at hb
  obtain ⟨r,_,rfl⟩ := mem_image.mp hb
  exact ⟨r,by simp [columns,support,singleton_subset_iff.mp bi,bj,bu]⟩

/-- Constraints for completing a geometric low family by high columns.
    The normal S and the label of each row are subsets of one basis B.
    Their binary dot product is the parity of the intersection size. -/
structure Geometry (C : Point → Word) : Prop where
  marked : Marked C
  pairs : ∀ i j, i ≠ j → 3 ≤ (C i ∩ C j).card
  triples : ∀ i j u, i ≠ j → i ≠ u → j ≠ u → (C i ∩ C j ∩ C u).Nonempty
  planes : ∃ B : Finset Word,
    code B = span ((low C).image C) ∧
    (∀ p ∈ low C, ∃! S, S ⊆ B ∧ S ≠ ∅ ∧ C p = plane B S) ∧
    ((B.card = 3 ∧ (low C).card = 7 ∧
       ∀ S ⊆ B, frequency B S = if S = ∅ then 1 else 2) ∨
     (B.card = 4 ∧ 7 ≤ (low C).card ∧ (low C).card ≤ 11 ∧
       ∀ S ⊆ B, frequency B S = if S = ∅ then 0 else 1))

theorem Indexing.geometry (e : Indexing x X R P) (h : Link x X) :
    Geometry (columns R P) :=
  ⟨e.marked h,e.pairs h,e.triples h,(e.marked h).planes⟩

/-- The low-plane representation applies to an actual point link with
    no additional intersection, dimension or enumeration assumption. -/
theorem link_planes (h : Link x X) :
    ∃ R P, Indexing x X R P ∧ Geometry (columns R P) := by
  obtain ⟨R,P,e⟩ := index_link h
  exact ⟨R,P,e,e.geometry h⟩

/-- Direct reduction of a hypothetical 29-block covering. The two
    original links share the same seven rows. Both indexings retain
    the underlying labels. The final exclusion is still required. -/
theorem geometry_of_29 {D : Design} (h : LeapsInBounds.CoveringDesign.IsCovering 15 8 4 D)
    (size : D.card = 29) :
    ∃ k x y X Y r, k ≠ 4 ∧ PairCase k x y X Y r ∧
      (∃ R P, Indexing x X R P ∧ Geometry (columns R P)) ∧
      (∃ R P, Indexing y Y R P ∧ Geometry (columns R P)) ∧
      (∑ i : Label, demand (missed (X ∪ Y)) i) ≤ 48 := by
  obtain ⟨k,x,y,X,Y,r,p,le,_⟩ := remaining h size
  have ne : k ≠ 4 := by rintro rfl; exact Scan.impossible p
  exact ⟨k,x,y,X,Y,r,ne,p,link_planes p.left,link_planes p.right,le⟩

#print axioms low_traces
#print axioms meet_lines
#print axioms link_triple
#print axioms Indexing.marked
#print axioms link_planes
#print axioms geometry_of_29
end C1584.LowCode

import LeapsInBounds.Proofs.Geo.LowCode
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
open scoped symmDiff
namespace C1584.LowCode

variable {L : Finset Word} {a b c : Word}

lemma Low.small (h : Low L) (ha : a ∈ span L) : a.card ≤ 8 := by
  by_cases hz : a = ∅
  · simp [hz]
  · exact (h.weight (mem_span.mp ha) hz).le

/-- Each coordinate in the union appears in four of the seven
    nonempty binary subsums, counting repeated sums with multiplicity. -/
lemma seven_weights (a b c : Word) :
    4 * (a ∪ b ∪ c).card =
    a.card + b.card + c.card + (a ∆ b).card + (a ∆ c).card +
      (b ∆ c).card + (a ∆ b ∆ c).card := by
  have h₀ := xor_card a b
  have h₁ := xor_card a c
  have h₂ := xor_card b c
  have h₃ := xor_card (a ∆ b) c
  have h₄ := xor_card (a ∩ c) (b ∩ c)
  rw [xor_inter] at h₃
  have h₅ := card_union_add_card_inter a b
  have h₆ := card_union_add_card_inter (a ∪ b) c
  rw [union_inter_distrib_right] at h₆
  have h₇ := card_union_add_card_inter (a ∩ c) (b ∩ c)
  omega

lemma add_mem (ha : a ∈ span L) (hb : b ∈ span L) : a ∆ b ∈ span L :=
  mem_span.mpr ((mem_span.mp ha).add (mem_span.mp hb))

lemma Low.avoid_three (h : Low L) (ha : a ∈ span L) (hb : b ∈ span L) (hc : c ∈ span L) :
    ∃ r : Row, r ∉ a ∧ r ∉ b ∧ r ∉ c := by
  have hm := seven_weights a b c
  have h₀ := h.small ha
  have h₁ := h.small hb
  have h₂ := h.small hc
  have h₃ := h.small (add_mem ha hb)
  have h₄ := h.small (add_mem ha hc)
  have h₅ := h.small (add_mem hb hc)
  have h₆ := h.small (add_mem (add_mem ha hb) hc)
  have hp : 0 < (a ∪ b ∪ c)ᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨r,hr⟩ := card_pos.mp hp
  simp only [mem_compl,mem_union,not_or] at hr
  exact ⟨r,hr.1.1,hr.1.2,hr.2⟩

lemma Low.avoid (h : Low L) {M : Finset Word} (hs : M ⊆ span L) (hm : M.card ≤ 3) :
    ∃ r : Row, ∀ a ∈ M, r ∉ a := by
  have alt : M.card = 0 ∨ M.card = 1 ∨ M.card = 2 ∨ M.card = 3 := by omega
  rcases alt with h₀|h₁|h₂|h₃
  · exact ⟨0,by rw [card_eq_zero.mp h₀]; simp⟩
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h₁
    obtain ⟨r,ha,_⟩ := h.avoid_three (hs (mem_singleton_self a)) (zero_mem L) (zero_mem L)
    exact ⟨r,by simpa using ha⟩
  · obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp h₂
    obtain ⟨r,ha,hb,_⟩ := h.avoid_three (hs (show a ∈ _ by simp))
      (hs (show b ∈ _ by simp)) (zero_mem L)
    exact ⟨r,by simp [ha,hb]⟩
  · obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp h₃
    obtain ⟨r,ha,hb,hc⟩ := h.avoid_three (hs (show a ∈ _ by simp))
      (hs (show b ∈ _ by simp)) (hs (show c ∈ _ by simp))
    exact ⟨r,by simp [ha,hb,hc]⟩

/-- A row of a 14-column, seven-ones array has only seven vacancies.
    If at most three nonzero words were absent from the low complements,
    some row would see all eight of its ones in the low complements. -/
theorem Low.atMostEleven (h : Low L)
    (cap : ∀ r : Row, (L.filter fun a => r ∉ a).card ≤ 7) : L.card ≤ 11 := by
  by_contra big
  have hm := h.many_words
  rcases h.geometry with ⟨h₈,_⟩ | ⟨h₁₆,hf⟩
  · omega
  let T := insert (∅ : Word) (L.image compl)
  have ht : T ⊆ span L := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact zero_mem _
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact comp_mem hb
  have he : (∅ : Word) ∉ L.image compl := by
    intro e
    obtain ⟨a,ha,hz⟩ := mem_image.mp e
    have := h.one ha
    rw [hz] at this
    simp at this
  have hm' : (span L \ T).card ≤ 3 := by
    rw [card_sdiff_of_subset ht]
    unfold T
    rw [card_insert_of_notMem he,card_image_of_injective _ compl_injective]
    omega
  obtain ⟨r,hr⟩ := h.avoid sdiff_subset hm'
  have hn : (separating L none (some r)).Nonempty := by
    by_contra h0
    have h1 : some r ∈ fiber L none := mem_filter.mpr ⟨row_mem _,
      not_nonempty_iff_eq_empty.mp h0⟩
    have h2 : none ∈ fiber L none := (fiber_iff _ _).mpr (by simp)
    obtain ⟨z,hz⟩ := card_eq_one.mp (hf none)
    rw [hz, mem_singleton] at h1 h2
    cases h1.trans h2.symm
  have hi : separating L none (some r) ⊆ (L.filter fun a => r ∉ a).image compl := by
    intro a ha
    obtain ⟨ha,hd⟩ := mem_filter.mp ha
    have har : r ∈ a := by simpa [diff,liftWord] using hd
    have haT : a ∈ T := by
      by_contra ht'
      exact hr a (mem_sdiff.mpr ⟨ha,ht'⟩) har
    rcases mem_insert.mp haT with rfl | hlow
    · simp at har
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hlow
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,mem_compl.mp har⟩,rfl⟩
  have hu := (card_le_card hi).trans (card_image_le.trans (cap r))
  have heq := half _ _ hn
  omega

abbrev Point := Fin 14

def low (C : Point → Word) : Finset Point := univ.filter fun p => (C p).card = 7

@[simp] lemma low_iff {C : Point → Word} {p : Point} : p ∈ low C ↔ (C p).card = 7 := by
  simp [low]

/-- Incidence data and the two intersection conclusions of the marked-link lemma.
    Columns are indexed by points, so coincidences are allowed at this stage. -/
structure Marked (C : Point → Word) : Prop where
  rows : ∀ r : Row, (univ.filter fun p => r ∈ C p).card = 7
  degree : ∀ p, 7 ≤ (C p).card
  pair : ∀ p ∈ low C, ∀ q ∈ low C, p ≠ q → (C p ∩ C q).card = 3
  triple : ∀ p ∈ low C, ∀ q ∈ low C, ∀ t ∈ low C, p ≠ q → p ≠ t → q ≠ t →
    (C p ∩ C q ∩ C t).card = 1 ∨ (C p ∩ C q ∩ C t).card = 3

variable {C : Point → Word}

lemma Marked.many (h : Marked C) : 7 ≤ (low C).card := by
  have ht : ∑ p, (C p).card = 105 := by
    calc
      _ = ∑ p : Point, ∑ r : Row, if r ∈ C p then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro p _
        rw [← sum_filter]
        simp
      _ = ∑ _ : Row, (7:ℕ) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro r _
        rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, Nat.mul_one, h.rows]
      _ = _ := by simp [Row]
  have hq : ∀ p ∈ (univ : Finset Point), 8 ≤
      (C p).card + if (C p).card = 7 then 1 else 0 := by
    intro p _
    have := h.degree p
    split <;> omega
  have he := sum_le_sum hq
  rw [sum_add_distrib, ht, ← sum_filter, sum_const, sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin] at he
  unfold low
  omega

lemma Marked.distinct (h : Marked C) : Set.InjOn C (low C) := by
  intro p hp q hq he
  by_contra ne
  have hm := h.pair p hp q hq ne
  rw [he,inter_self, low_iff.mp hq] at hm
  contradiction

lemma Marked.supports (h : Marked C) : Low ((low C).image C) where
  many := (card_image_of_injOn h.distinct).symm ▸ h.many
  size := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact low_iff.mp hp
  pair := by
    intro a ha b hb ne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    exact h.pair p hp q hq (fun e => ne (congrArg C e))
  triple := by
    intro a ha b hb c hc ab ac bc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hc
    exact h.triple p hp q hq t ht (fun e => ab (congrArg C e))
      (fun e => ac (congrArg C e)) (fun e => bc (congrArg C e))

lemma Marked.cap (h : Marked C) (r : Row) :
    (((low C).image C).filter fun a => r ∉ a).card ≤ 7 := by
  have hs : (((low C).image C).filter fun a => r ∉ a) ⊆
      (univ.filter fun p => r ∉ C p).image C := by
    intro a ha
    obtain ⟨hu,hr⟩ := mem_filter.mp ha
    obtain ⟨p,_,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hr⟩,rfl⟩
  have hh := card_filter_add_card_filter_not (s := univ) (fun p => r ∈ C p)
  rw [h.rows r,card_univ,Fintype.card_fin] at hh
  exact (card_le_card hs).trans (card_image_le.trans (by omega))

/-- Indexed version for a 15-row covering by seven-sets.
    The rank-three case uses precisely seven distinct low points. -/
theorem Marked.bounds (h : Marked C) :
    let S := (low C).image C
    (∀ w ∈ span S, w ≠ ∅ → w.card = 8) ∧
    (((low C).card = 7 ∧ (span S).card = 8 ∧ ∀ i, (fiber S i).card = 2) ∨
     (7 ≤ (low C).card ∧ (low C).card ≤ 11 ∧ (span S).card = 16 ∧
        ∀ i, (fiber S i).card = 1)) := by
  refine ⟨fun _ hw => h.supports.weight (mem_span.mp hw),?_⟩
  have hs := h.supports.many_words
  have hu := h.supports.atMostEleven h.cap
  rw [card_image_of_injOn h.distinct] at hs hu
  have hl := h.many
  rcases h.supports.geometry with ⟨h₈,hf⟩ | ⟨h₁₆,hf⟩
  · exact Or.inl ⟨by omega,h₈,hf⟩
  · exact Or.inr ⟨hl,hu,h₁₆,hf⟩

#print axioms Low.atMostEleven
#print axioms Marked.bounds
end C1584.LowCode
